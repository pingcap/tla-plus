#!/usr/bin/env python3
"""Run bounded add-index checks and prove that passing scenarios are reached."""

import argparse
import concurrent.futures
import hashlib
import json
import pathlib
import re
import subprocess
import tempfile
import time


SOURCE = pathlib.Path(__file__).resolve().parent


def input_hashes(paths):
    result = {}
    for path in sorted(paths):
        try:
            result[str(path)] = hashlib.sha256(path.read_bytes()).hexdigest()
        except OSError:
            result[str(path)] = None
    return result


def tla_value(value):
    if isinstance(value, bool):
        return "TRUE" if value else "FALSE"
    if isinstance(value, (str, int)):
        return json.dumps(value)
    raise ValueError(f"Unsupported TLC constant: {value!r}")


def run_one(args, output, suite, case, coverage=False):
    case_id = suite["module"] + "-" + case["name"]
    if coverage:
        case_id += "-coverage"
    directory = output / case_id
    directory.mkdir()
    constants = {**suite["constants"], **case.get("constants", {})}
    invariants = suite["invariants"] + case.get("checks", [])
    expected = case.get("expect")
    if coverage:
        expected = case["coverage"]
        invariants = invariants + [expected]
    config = directory / "model.cfg"
    config.write_text("CONSTANTS\n" + "\n".join(
        f"  {key} = {tla_value(value)}" for key, value in constants.items()
    ) + "\nSPECIFICATION Spec\n" + "\n".join(
        "INVARIANT " + name for name in invariants
    ) + "\n")
    command = [args.java, "-Xmx1g", "-XX:+UseParallelGC", "-cp", args.jar,
               "tlc2.TLC", "-workers", "1", "-fp", "0", "-deadlock",
               "-noGenerateSpecTE", "-metadir", str(directory / "states"),
               "-config", str(config), suite["module"] + ".tla"]
    started = time.monotonic()
    try:
        process = subprocess.run(command, cwd=SOURCE, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 timeout=args.timeout, check=False)
        text = process.stdout
        exit_code = process.returncode
    except subprocess.TimeoutExpired as error:
        text = error.stdout or ""
        if isinstance(text, bytes):
            text = text.decode(errors="replace")
        text += "\nRunner timeout: TLC did not complete.\n"
        exit_code = None
    (directory / "tlc.log").write_text(text)
    violations = re.findall(r"^Error: Invariant (\w+) is violated\.$", text, re.M)
    errors = re.findall(r"^Error: (.*)$", text, re.M)
    if expected:
        valid = (exit_code == 12 and violations == [expected]
                 and all(error == f"Invariant {expected} is violated."
                         or "behavior up to this point" in error
                         for error in errors)
                 and "State 1:" in text and "Finished in " in text)
    else:
        valid = (exit_code == 0 and not errors
                 and "Model checking completed. No error has been found." in text
                 and "Finished in " in text)
    stats = re.search(r"^(\d+) states generated, (\d+) distinct states found, "
                      r"(\d+) states left on queue\.", text, re.M)
    if not expected:
        valid = valid and stats is not None and int(stats[3]) == 0
    result = {"case": case_id, "ok": bool(valid), "expected": expected or "pass",
              "exit_code": exit_code, "violations": violations,
              "seconds": round(time.monotonic() - started, 3),
              "command": command, "cwd": str(SOURCE),
              "log": str(directory / "tlc.log"),
              "trace_states": len(re.findall(r"^State \d+:", text, re.M)),
              "generated": int(stats[1]) if stats else None,
              "distinct": int(stats[2]) if stats else None}
    (directory / "run.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def run_case(args, output, suite, case):
    results = [run_one(args, output, suite, case)]
    if results[0]["ok"] and not case.get("expect"):
        if not case.get("coverage"):
            results[0]["ok"] = False
            results[0]["reason"] = "Passing case has no reachability check"
        else:
            results.append(run_one(args, output, suite, case, coverage=True))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--java", default="java")
    parser.add_argument("--jar", required=True, help="Path to tla2tools.jar")
    parser.add_argument("--output", type=pathlib.Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--case", action="append", default=[],
                        help="Run only this case name (repeatable)")
    parser.add_argument("manifests", nargs="*", type=pathlib.Path)
    args = parser.parse_args()
    if args.jobs < 1 or args.timeout < 1:
        parser.error("--jobs and --timeout must be positive")
    args.jar = str(pathlib.Path(args.jar).resolve(strict=True))
    output = (args.output or pathlib.Path(tempfile.mkdtemp(
        prefix="fast-add-index-checks-"))).resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        parser.error("--output must be an empty directory")
    manifests = args.manifests or [SOURCE / "FastAddIndexSQL.cases.json",
                                  SOURCE / "FastAddIndexHistoryDML.cases.json",
                                  SOURCE / "FastAddIndexDifferentHandleDML.cases.json",
                                  SOURCE / "FastAddIndexMixedHistoryDML.cases.json"]
    tasks = []
    case_ids = set()
    source_files = {SOURCE / "FastAddIndexLookup.tla",
                    SOURCE / "FastAddIndexSQLLookup.tla",
                    pathlib.Path(__file__).resolve(), pathlib.Path(args.jar)}
    for path in manifests:
        suite = json.loads(path.read_text())
        source_files.update({path.resolve(), SOURCE / (suite["module"] + ".tla")})
        for case in suite["cases"]:
            if not args.case or case["name"] in args.case:
                case_id = suite["module"] + "-" + case["name"]
                if case_id in case_ids:
                    parser.error("Duplicate case ID: " + case_id)
                case_ids.add(case_id)
                tasks.append((suite, case))
    if not tasks:
        parser.error("No matching cases")
    selected = {case["name"] for _, case in tasks}
    if set(args.case) - selected:
        parser.error("Unknown case: " + ", ".join(sorted(set(args.case) - selected)))
    initial_hashes = input_hashes(source_files)
    missing = [path for path, value in initial_hashes.items() if value is None]
    if missing:
        parser.error("Required input cannot be read: " + ", ".join(missing))
    results = []
    print(f"Output: {output}", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = {pool.submit(run_case, args, output, suite, case): case["name"]
                   for suite, case in tasks}
        for future in concurrent.futures.as_completed(futures):
            try:
                case_results = future.result()
            except Exception as error:
                case_results = [{"case": futures[future], "ok": False,
                                 "reason": str(error)}]
            results.extend(case_results)
            for result in case_results:
                print(f"{'OK' if result['ok'] else 'FAIL'} {result['case']}: "
                      f"{result.get('expected', result.get('reason'))}", flush=True)
    final_hashes = input_hashes(source_files)
    changed = [path for path in initial_hashes if initial_hashes[path] != final_hashes[path]]
    summary = {"ok": all(result["ok"] for result in results) and not changed,
               "cases": len(tasks), "runs": len(results),
               "results": sorted(results, key=lambda result: result["case"]),
               "sha256": initial_hashes, "inputs_changed_during_run": changed}
    (output / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"{'PASS' if summary['ok'] else 'FAIL'}: {len(tasks)} cases, "
          f"{len(results)} TLC runs; summary: {output / 'summary.json'}")
    return 0 if summary["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
