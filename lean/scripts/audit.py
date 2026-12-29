#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Adapted from the large-drop verification script. See NOTICE.
"""Audit the 22 numbered results and four supporting results with Lean 4.35.0."""

import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib


# Keep paths relative to the installation, even when scripts/ is a symlink.
ROOT = Path(__file__).absolute().parents[1]
CHALLENGE = "DropChallenge"
SOLUTION = "RegistrySolution"
COMPARED = [
    "OneDrop.Results.theorem_1_1",
    "OneDrop.Results.theorem_1_2",
    "OneDrop.Results.corollary_1_3",
]
DIAMETER = "OneDrop.Results.corollary_1_3_diameter"
SUPPORT = {
    DIAMETER: "Quotient diameter in 1.3",
    "OneDrop.Results.proposition_5_2_leaf_cut": "Leaf and cut marginal in 5.2",
    "OneDrop.realizable_all": "Nonempty hypotheses in 1.2",
    "OneDrop.Results.coefficient_facts": "Coefficients in 1.1",
}
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
MATHLIB_REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
IDENT = r"[^\W\d][\w']*"
NAME = re.compile(rf"{IDENT}(?:\.{IDENT})*")
REPORT = re.compile(
    rf"^'({NAME.pattern})'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$",
    re.MULTILINE,
)


def text(file):
    return (ROOT / file).read_text(encoding="utf-8-sig")


def check_project():
    for module in (SOLUTION, CHALLENGE):
        if not text(f"{module}.lean").strip():
            raise ValueError(f"Empty module {module}")
    if text("lean-toolchain").strip() != "leanprover/lean4:v4.35.0":
        raise ValueError("Expected Lean 4.35.0")
    lake = tomllib.loads(text("lakefile.toml"))
    defaults = lake["defaultTargets"]
    libraries = {lib["name"] for lib in lake["lean_lib"]}
    if sorted(defaults) != sorted([SOLUTION, CHALLENGE]) or not libraries.issuperset(defaults):
        raise ValueError(f"Expected default libraries {SOLUTION} and {CHALLENGE}")
    manifest = json.loads(text("lake-manifest.json"))
    required = [p["rev"] for p in lake["require"] if p["name"] == "mathlib"]
    locked = [(p["inputRev"], p["rev"]) for p in manifest["packages"] if p["name"] == "mathlib"]
    if required != ["v4.35.0"] or locked != [("v4.35.0", MATHLIB_REV)]:
        raise ValueError("Expected the pinned mathlib v4.35.0 dependency")
    config = json.loads(text("comparator.json"))
    if (config["solution_module"] != SOLUTION or config["challenge_module"] != CHALLENGE
            or config["theorem_names"] != COMPARED
            or sorted(config["permitted_axioms"]) != sorted(PERMITTED)):
        raise ValueError("Unexpected comparator modules, theorem names or permitted axioms")
    commands = [f"module public import {SOLUTION}"]
    commands.extend(f"#check @{name} #print axioms {name}" for name in COMPARED)
    if code_only(text("PrintAxioms.lean")).split() != " ".join(commands).split():
        raise ValueError("PrintAxioms.lean must list the three comparator targets in order")


def read_claims(stream):
    rows = csv.reader(stream, delimiter="\t", strict=True)
    header = next(rows, [])
    keys = ("paper_claim", "lean_declaration", "comparator")
    if any(header.count(key) != 1 for key in keys):
        raise ValueError("CLAIM_MAP.tsv has missing or duplicate columns")
    numbers = set()
    locations = {}
    compared = {}
    for row in rows:
        if not row:
            continue
        where = f"CLAIM_MAP.tsv:{rows.line_num}"
        if len(row) != len(header):
            raise ValueError(f"{where}: expected {len(header)} fields")
        label, name, flag = (row[header.index(key)].strip() for key in keys)
        match = re.fullmatch(r"(?:Theorem|Corollary|Proposition|Lemma) (\d+\.\d+)", label)
        if not match or match[1] in numbers:
            raise ValueError(f"{where}: invalid or repeated claim {label!r}")
        if (not NAME.fullmatch(name) or not name.startswith("OneDrop.")
                or name in locations or name in SUPPORT):
            raise ValueError(f"{where}: invalid or repeated declaration {name!r}")
        if flag not in ("yes", "no"):
            raise ValueError(f"{where}: expected yes or no in comparator column")
        numbers.add(match[1])
        locations[name] = rows.line_num
        if flag == "yes":
            compared[match[1]] = name
    expected = {f"{s}.{i}" for s, n in enumerate((3, 7, 4, 2, 6), 1) for i in range(1, n + 1)}
    if numbers != expected or compared != dict(zip(("1.1", "1.2", "1.3"), COMPARED)):
        raise ValueError("Expected all 22 numbered claims and the three Section 1 comparator targets")
    locations.update(SUPPORT)
    return locations


# Skip line comments, nested block comments and literals without joining tokens
# on either side. Retain newlines for diagnostics and command boundaries.
TOKEN = re.compile(r'''--[^\n]*|/-|'"'|r(#+)".*?"\1|"(?:[^"\\]|\\.)*"''', re.DOTALL)
BLOCK = re.compile(r"/-|-/")
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|csimp|"
    r"skipKernelTC|ofReduceBool|ofReduceNat|trustCompiler)\b|\bdecide\s*\+\s*native\b"
)


def code_only(source):
    parts = []
    pos = 0
    while token := TOKEN.search(source, pos):
        parts.append(source[pos:token.start()])
        pos = token.end()
        if token[0] == "/-":
            depth = 1
            while depth:
                marker = BLOCK.search(source, pos)
                if not marker:
                    raise ValueError("Unclosed Lean block comment")
                depth += 1 if marker[0] == "/-" else -1
                pos = marker.end()
        parts.append(" " + "\n" * source.count("\n", token.start(), pos))
    parts.append(source[pos:])
    return "".join(parts)


# Restrict the exception to the complete proof bodies of the named theorems.
COMMAND = re.compile(
    r"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:public|private|noncomputable|protected)[ \t]+)*"
    r"(namespace|section|end|theorem|lemma|def|abbrev|instance|example|variable|include|omit|open)\b"
    rf"(?:[ \t]+({NAME.pattern}))?", re.MULTILINE,
)


def without_open_goals(code):
    scopes = []
    found = set()
    commands = list(COMMAND.finditer(code))
    for i, command in enumerate(commands):
        kind, name = command.groups()
        if kind in ("namespace", "section"):
            scopes.append(name if kind == "namespace" else "")
        elif kind == "end" and scopes:
            scopes.pop()
        elif kind in ("theorem", "lemma") and name:
            full = ".".join(filter(None, [*scopes, name]))
            if full not in COMPARED:
                continue
            end = commands[i + 1].start() if i + 1 < len(commands) else len(code)
            body = code[command.end():end].partition(":=")[2]
            if full in found or not re.fullmatch(r"\s*(?:by\s+)?sorry\s*", body):
                raise ValueError(f"Expected one open proof for {full}")
            found.add(full)
            start = end - len(body)
            code = code[:start] + body.replace("sorry", "     ") + code[end:]
    if found != set(COMPARED):
        raise ValueError(f"Missing open proofs for {sorted(set(COMPARED) - found)}")
    return code


def lean_files(folder, ancestors=()):
    # Include hidden files and linked source directories. Never follow a cycle.
    here = folder.resolve()
    if here in ancestors:
        raise ValueError(f"Cyclic source directory {folder.relative_to(ROOT)}")
    for path in sorted(folder.iterdir()):
        if path.name in (".lake", ".git"):
            continue
        if path.is_dir():
            yield from lean_files(path, (*ancestors, here))
        elif path.suffix == ".lean":
            yield path


def scan_source(rel, source, local):
    challenge = rel == f"{CHALLENGE}.lean"
    try:
        code = code_only(source)
        if challenge:
            code = without_open_goals(code)
    except ValueError as error:
        raise ValueError(f"{rel}: {error}") from error
    for module in re.findall(rf"\bimport\s+(?:all\s+)?({IDENT})", code):
        if module == CHALLENGE or (challenge and module in local):
            raise ValueError(f"{rel}: unexpected import of {module} in the comparison")
    match = FORBIDDEN.search(code)
    if match:
        line = code.count("\n", 0, match.start()) + 1
        raise ValueError(f"{rel}:{line}: forbidden Lean construct {match[0]!r}")


def scan_sources():
    local = {p.stem for p in ROOT.iterdir() if p.is_dir() or p.suffix == ".lean"}
    for path in lean_files(ROOT):
        scan_source(path.relative_to(ROOT).as_posix(), text(path), local)


def parse_reports(names, output):
    reports = {}
    for match in REPORT.finditer(output):
        name, listing = match.groups()
        if name in reports:
            raise ValueError(f"Duplicate axiom report for {name}")
        axioms = {a.strip() for a in listing.split(",")} if listing else set()
        if extra := axioms - PERMITTED:
            raise ValueError(f"{name} has unapproved dependencies: {sorted(extra)}")
        reports[name] = sorted(axioms)
    expected = set(names)
    if reports.keys() != expected:
        raise ValueError(f"Missing reports {sorted(expected - reports.keys())}, "
                         f"unexpected reports {sorted(reports.keys() - expected)}")
    return reports


def lean(argument, query=None):
    run = subprocess.run(["lake", "env", "lean", argument], cwd=ROOT, input=query,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    if run.returncode:
        sys.stderr.write(run.stdout)
        run.check_returncode()
    return run.stdout


def probe(names):
    version = lean("--version")
    if not re.search(r"\bversion 4\.35\.0[,)]", version):
        raise ValueError(f"Expected Lean 4.35.0, got {version.strip()}")
    printed = parse_reports(COMPARED, lean("PrintAxioms.lean"))
    query = f"import {SOLUTION}\n" + "".join(f"#print axioms {name}\n" for name in names)
    reports = parse_reports(names, lean("--stdin", query))
    if any(printed[name] != reports[name] for name in COMPARED):
        raise ValueError("PrintAxioms.lean and the full probe disagree")
    return reports


def markdown(reports, locations):
    print("# Kernel axiom audit\n")
    print("The audit covers the 22 numbered claims and four supporting results. "
          "The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. "
          "See CLAIM_MAP.tsv for the hypotheses and scope of each result.\n")
    print("| Lean declaration | Claim map line or supporting result | Kernel axioms |")
    print("| --- | --- | --- |")
    for name, location in locations.items():
        uses = ", ".join(f"`{a}`" for a in reports[name]) or "None"
        print(f"| `{name}` | {location} | {uses} |")


def self_test():
    def reject(function, *args):
        try:
            function(*args)
        except ValueError:
            return
        raise ValueError(f"{function.__name__} accepted an invalid fixture")

    report = f"'{DIAMETER}' depends on axioms:\n [propext,\n Quot.sound]"
    if parse_reports([DIAMETER], report) != {DIAMETER: ["Quot.sound", "propext"]}:
        raise ValueError("Wrapped axiom report failed")
    for bad in ("", report.replace("propext", "sorryAx"), report + "\n" + report,
                report + "\n'Other' does not depend on any axioms"):
        reject(parse_reports, [DIAMETER], bad)

    local = {SOLUTION, CHALLENGE, "OneDrop"}
    comments = '/-- Some copies admit /- sorry -/ a map. -/\n-- axiom\n'
    scan_source("Proof.lean", comments + 'def s := "-- /- sorry"\n', local)
    for bad in ("sorry", "admit", "axiom bad : False", "decide /- gap -/ +native",
                "import DropChallenge", "/- unclosed"):
        reject(scan_source, "Proof.lean", comments + bad, local)

    file = f"{CHALLENGE}.lean"
    goals = "".join(f"theorem {name.split('.')[-1]} : True := by\n  sorry\n" for name in COMPARED)
    challenge = comments + "namespace OneDrop.Results\n" + goals + "end OneDrop.Results\n"
    scan_source(file, challenge, local)
    scan_source(file, challenge.replace("by\n  sorry", "by sorry"), local)
    for bad in (challenge + "example : True := by sorry", challenge.replace("by\n  sorry", "by trivial", 1),
                challenge + "axiom extra : True", challenge.replace("OneDrop.Results", "Other"),
                challenge.replace("theorem_1_1", "other"), "import OneDrop.Model\n" + challenge,
                challenge.replace("by\n  sorry", "by exact sorry", 1)):
        reject(scan_source, file, bad, local)
    print("PASS Axiom report, source scan and challenge controls.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--test", action="store_true", help="run text fixtures without Lean")
    modes.add_argument("--scan", action="store_true", help="check release inputs and sources without Lean")
    modes.add_argument("--markdown", action="store_true", help="write the verified audit to standard output")
    modes.add_argument("--after-build", action="store_true", help="reuse the scan and build in check.sh")
    args = parser.parse_args()
    if args.test:
        self_test()
        return
    check_project()
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8-sig", newline="") as stream:
        locations = read_claims(stream)
    if not args.after_build:
        scan_sources()
        if args.scan:
            print("PASS Source scan, release configuration and 22 numbered claims.")
            return
        subprocess.run(["lake", "--no-cache", "build"], cwd=ROOT, stdout=sys.stderr, check=True)
    reports = probe(locations)
    if args.markdown:
        markdown(reports, locations)
    else:
        print(f"PASS All {len(reports)} solution declarations use only permitted axioms. "
              "The three reports from PrintAxioms.lean agree.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, csv.Error, subprocess.CalledProcessError) as error:
        sys.exit(f"Audit failed: {error}")
