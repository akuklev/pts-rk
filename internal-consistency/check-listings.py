"""Match verbatim listings and build the PDF destinations for their Rocq badges."""
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import argparse
import hashlib
import tarfile
import json
import zipfile
import os
import re

paper = Path(__file__).resolve().parent
repo = paper.parent
sc = repo / "theories/self_consistency"
fr = sc / "hw_transfer/FiniteReflection"
hw = Path(os.environ.get("HW_ROCQ", repo / "_build/hw-nov30/work/roots/repository/rocq")).resolve()
sources = [
    sc/"NativeProofCodes.v", sc/"ExplicitBinaryProofs.v", sc/"ExplicitBinaryProofs.v",
    sc/"ExplicitBinaryProofs.v", sc/"ArithmeticCheckerArithmetization.v",
    fr/"Trace.v", fr/"Use.v", sc/"ArithmeticCutCheckerTrace.v",
    sc/"manuscript_step2/source_coherence/formation_depth/operator/equality/final_completion/complete/Endpoint.v",
    hw/"EAHReverseTranslation.v", hw/"HConsistencyNativeComplete.v", fr/"Trace.v",
    repo/"docs/direct-r-handoff/verification/step3-proof-specific/Direct.v",
    sc/"hw_transfer/RankFragmentTarget/Instance.v",
    fr/"Reading.v", fr/"Reading.v", fr/"Reading.v", fr/"Inference.v", fr/"Diagram.v",
    fr/"Diagram.v", fr/"Specialize.v", fr/"Trace.v", fr/"Witness.v", fr/"Witness.v", fr/"Witness.v",
    repo/"theories/Interpretation_of_R/functional/DirectRFirstOrder.v",
    repo/"theories/Interpretation_of_R/functional/DirectRFirstOrder.v",
    repo/"theories/Interpretation_of_R/functional/DirectRTheorem7.v", fr/"Use.v", fr/"Witness.v",
    fr/"Use.v", fr/"Use.v",
]

# Declarations referred to in the prose outside the verbatim extracts.
extra_sources = [
    repo/"theories/Syntax.v", repo/"theories/Ranks.v",
    sc/"ArithmeticDoubleTowerDomain.v", hw/"CertifiedForwardTranslation.v",
    sc/"hw_transfer/AppendixA/FiniteModel.v", sc/"hw_transfer/ModelData/Table.v",
    sc/"hw_transfer/Robinson/ModelDiagram.v",
]
window = sc/"direct_witness/window"
tower_reading = sc/"direct_witness/cut_reading/Reading.v"

constructive = sc/"direct_witness/constructive_window"
combinatory = repo/"theories/CombinatoryLogic-rk"
equations = sc/"hw_transfer/Pi1Reflection/Equations.v"
comparison = sc/"hw_transfer/Pi1Comparison"
cut_sources = [comparison/name for name in ("Padding.v", "Equation.v", "Removal.v")]

limits = sc/"hw_transfer/Pi1Limits"
limit_sources = [limits/name for name in ("ConstructiveOrigin.v", "ExplodingH.v", "Origin.v", "TableTest.v")]
margin_sources = [limits/name for name in ("ShortcutTuple.v", "ConstructiveMargin.v")]
numeric_sources = [limits/name for name in ("DirectNumbers.v", "SecondOrderBounds.v")]
readback_sources = [limits/name for name in ("ReverseGround.v", "FiniteCostReadCriterion.v")]
ground_sources = [limits/"GroundProofDiagram.v"]
calibration_sources = [limits/"CalibratedForward.v"]
resource_sources = [limits/"GroundProofCostDiagram.v"]
stock_sources = [limits/"TransferStock.v"]
range_sources = [limits/"GroundOpenRange.v"]
binder_sources = [limits/"GroundBinderCanonical.v"]
input_bound_sources = [limits/"GroundBinderInputBound.v"]
polynomial_sources = [limits/"GroundBinderPolynomialBound.v"]

def module_name(path):
    names = {tower_reading: "TowerReading", constructive/"Endpoint.v": "WindowWitness",
             constructive/"Search.v": "WindowSearch"}
    return names.get(path, path.stem)

declaration = re.compile(
    r"^(Definition|Fixpoint|Inductive|Instance|Lemma|Theorem|Example) (\w+)", re.M)
proof_kinds = {"Theorem", "Lemma", "Example"}


@dataclass(frozen=True)
class Entry:
    path: Path
    name: str
    kind: str
    first: int
    last: int

    @property
    def key(self):
        return f"{module_name(self.path)}.{self.name}"

    @property
    def badge(self):
        return "Proof" if self.kind in proof_kinds else "Def"


def locate(path, name, full_definitions=False):
    lines = path.read_text().splitlines()
    starts = [(i, m[1]) for i, line in enumerate(lines)
              if (m := declaration.match(line)) and m[2] == name]
    if len(starts) != 1:
        raise ValueError(f"Expected one declaration of {name} in {path}")
    first, kind = starts[0]
    for i in range(first, len(lines)):
        if i > first and declaration.match(lines[i]):
            break
        if kind in proof_kinds:
            ended = re.search(r"\b(?:Qed|Defined)\.\s*$", lines[i])
        else:
            ended = lines[i].rstrip().endswith(".")
        if full_definitions and ended and kind not in proof_kinds and i + 1 < len(lines) and lines[i+1].lstrip().startswith("Proof."):
            for j in range(i+1, len(lines)):
                if re.search(r"\b(?:Qed|Defined)\.\s*$", lines[j]):
                    return Entry(path, name, kind, first + 1, j + 1)
            raise ValueError(f"Unterminated proof of {name} in {path}")
        if ended:
            return Entry(path, name, kind, first + 1, i + 1)
    raise ValueError(f"Missing end of {path}:{name}")


def collect(article, sources, extra_sources, full_definitions=False):
    article = article.read_text()
    blocks = re.findall(r"^```coq\n(.*?)\n```$", article, re.M | re.S)
    if len(blocks) != len(sources):
        raise ValueError(f"Found {len(blocks)} extracts for {len(sources)} sources")
    entries, marks, expected = {}, [], Counter()
    for listing, (block, path) in enumerate(zip(blocks, sources), 1):
        content = path.read_text()
        if content.count(block + "\n") != 1:
            raise ValueError(f"Cannot identify verbatim extract in {path}: {block.splitlines()[0]}")
        declarations = list(declaration.finditer(block))
        if not declarations:
            raise ValueError(f"No badge target for extract {listing}")
        for match in declarations:
            entry = locate(path, match[2], full_definitions)
            line = block.count("\n", 0, match.start()) + 1
            if content.count("\n", 0, content.index(block)) + line != entry.first:
                raise ValueError(f"Misplaced badge for {entry.key}")
            entries[entry.key] = entry
            marks.append((listing, line, entry))
            expected[entry.key] += 1
    files = {module_name(path): path for path in [*sources, *extra_sources]}
    if len(files) != len(set([*sources, *extra_sources])):
        raise ValueError("Ambiguous Rocq module basename")
    for badge, key in re.findall(r"Rocq(Def|Proof)\{([\w.]+)\}", article):
        module, name = key.split(".")
        entry = locate(files[module], name, full_definitions)
        if entry.badge != badge:
            raise ValueError(f"Wrong badge kind for {key}")
        entries[key] = entry
        expected[key] += 1
    return entries, marks, expected


def archive_path(path):
    if path.is_relative_to(hw):
        return Path("Hw/rocq") / path.relative_to(hw)
    return path.relative_to(repo)


def verified_units(track):
    directory = repo/"docs/direct-r-handoff/verification"/track
    archive = directory/"evidence.tar.gz"
    receipt = json.loads((directory/"receipt.json").read_text())
    digest = receipt["archive_sha256"]
    if hashlib.sha256(archive.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Evidence archive differs from its receipt: {archive}")
    with tarfile.open(archive, "r:gz") as evidence:
        if track in {"pi1-limits/open-range", "pi1-limits/original-matrix", "pi1-limits/original-matrix/input-bound"}:
            sources = {}
            for name, row in receipt["units"].items():
                source = hashlib.sha256(evidence.extractfile(f"{name}.v").read()).hexdigest()
                if source != row["source"]:
                    raise ValueError(f"Frozen source differs from its receipt: {name}")
                sources[f"Pi1Limits.{name}"] = source
            return sources
        return json.load(evidence.extractfile("sources.json"))


def checked_files(entries, updated):
    receipt = repo / "docs/direct-r-handoff/verification/finite-reflection/badge-sources.json"
    expected = json.loads(receipt.read_text())["files"]
    if updated:
        receipt = repo / "docs/direct-r-handoff/verification/diagram-pilots/badge-sources.json"
        expected.update(json.loads(receipt.read_text())["files"])
        receipt = repo / "docs/direct-r-handoff/verification/constructive-window/badge-sources.json"
        expected.update(json.loads(receipt.read_text())["files"])
        observation = window.parent/"Observation.v"
        expected[str(archive_path(equations))] = verified_units("pi1-converse")["Pi1Reflection.Equations"]
        cut_units = verified_units("pi1-comparison")
        for path in cut_sources:
            expected[str(archive_path(path))] = cut_units[f"Pi1Comparison.{path.stem}"]
        limit_units = verified_units("pi1-limits/source-recovery")
        for path in limit_sources:
            expected[str(archive_path(path))] = limit_units[f"Pi1Limits.{path.stem}"]
        margin_units = verified_units("pi1-limits/relative-margin")
        for path in margin_sources:
            expected[str(archive_path(path))] = margin_units[f"Pi1Limits.{path.stem}"]
        numeric_units = verified_units("pi1-limits/numerical-transfer")
        for path in numeric_sources:
            expected[str(archive_path(path))] = numeric_units[f"Pi1Limits.{path.stem}"]
        for name, sources in [("countermodel-readback", readback_sources), ("ground-ranks", ground_sources),
                              ("graph-calibration", calibration_sources), ("ground-resources", resource_sources),
                              ("fixed-stock", stock_sources), ("open-range", range_sources),
                              ("original-matrix", binder_sources), ("original-matrix/input-bound", input_bound_sources),
                              ("original-matrix/polynomial", polynomial_sources)]:
            table = verified_units(f"pi1-limits/{name}")
            for path in sources:
                expected[str(archive_path(path))] = table[f"Pi1Limits.{path.stem}"]
        horn_inventory = repo/"docs/direct-r-handoff/verification/combinatory-internal-horn-2026-10-23/audit.td6KVY/source-after.log"
        horn_sources = {str(archive_path(combinatory/name))
                        for name in ("HornInternalSoundness.v", "HornProofEncoding.v")}
        for line in horn_inventory.read_text().splitlines():
            digest, path = line.split(maxsplit=1)
            if path in horn_sources:
                expected[path] = digest
        expected[str(archive_path(observation))] = verified_units("direct-witness-pilot")["DirectWitness.Observation"]["source"]
        units = verified_units("direct-window")
        for path in {e.path for e in entries.values() if e.path.is_relative_to(window)}:
            library = "DirectWindowSource" if path.parent == window/"source" else "DirectWindow"
            expected[str(archive_path(path))] = units[f"{library}.{path.stem}"]["source"]
    files = {path: path.read_bytes() for path in sorted({e.path for e in entries.values()})}
    for path, data in files.items():
        if hashlib.sha256(data).hexdigest() != expected.get(str(archive_path(path))):
            raise ValueError(f"Badge source differs from the verified revision: {path}")
    return files


def write_sources(work, entries, marks, expected, files, updated):
    (work/"rocq").mkdir()
    with zipfile.ZipFile(work/"Rocq-sources.zip", "w", zipfile.ZIP_DEFLATED) as archive:
        for path, data in files.items():
            (work/"rocq"/(module_name(path)+".v")).write_bytes(data)
            member = zipfile.ZipInfo(str(archive_path(path)))
            archive.writestr(member, data, compress_type=zipfile.ZIP_DEFLATED)
        if updated:
            evidence = repo/"docs/direct-r-handoff/verification/direct-window"
            checked = json.loads((evidence/"receipt.json").read_text())["artifacts"]
            for name in ("t.bin", "K.bin", "witness.bin"):
                data = (evidence/name).read_bytes()
                if hashlib.sha256(data).hexdigest() != checked[name]:
                    raise ValueError(f"Certificate differs from the checked artifact: {name}")
                archive.writestr(zipfile.ZipInfo("certificate/"+name), data,
                                 compress_type=zipfile.ZIP_DEFLATED)
    with (work/"rocq-lines.tex").open("w") as out:
        for listing, line, entry in marks:
            print(rf"\RocqLine{{{listing}}}{{{line}}}{{\Rocq{entry.badge}{{{entry.key}}}}}", file=out)
    with (work/"rocq-sources.tex").open("w") as out:
        for e in entries.values():
            filename = module_name(e.path) + ".v"
            print(rf"\RocqSource{{{e.key}}}{{{filename}}}{{{e.first}}}{{{e.last}}}", file=out)
    with (work/"rocq-links.tsv").open("w") as out:
        for key, count in expected.items():
            print(f"rocq.{key}\t{count}", file=out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-dir", type=Path)
    edition = parser.add_mutually_exclusive_group()
    edition.add_argument("--archived", dest="updated", action="store_false",
                         help="check the archived H/R edition")
    edition.add_argument("--updated", dest="updated", action="store_true",
                         help=argparse.SUPPRESS)
    parser.set_defaults(updated=True)
    args = parser.parse_args()
    article = paper/"archive/h-r/Internal-consistency.tex"
    if args.updated:
        article = paper/"PTSrk_internal-consistency.tex"
        sources = [
            combinatory/"HornInternalSoundness.v",
            sc/"NativeProofCodes.v", *[sc/"ExplicitBinaryProofs.v"]*3,
            *[sc/"ArithmeticCheckerArithmetization.v"]*2, window.parent/"Observation.v", sc/"ArithmeticCutCheckerTrace.v",
            sc/"manuscript_step2/source_coherence/formation_depth/operator/equality/final_completion/complete/Endpoint.v",
            window/"Sequent.v", window/"Ports.v", window/"Sheet.v", window/"source/Witness.v",
            window/"source/Export.v", window/"Frontier.v", window/"Query.v", window/"Query.v",
            window/"source/Export.v", window/"source/Export.v", window/"Observer.v",
            window/"Proposition.v", window/"Public.v", window/"Public.v", window/"Rectangle.v",
            constructive/"Search.v", constructive/"Reading.v", constructive/"Reading.v",
            constructive/"Bounded.v", constructive/"Cover.v", constructive/"Endpoint.v", constructive/"Endpoint.v",
            *[repo/"docs/direct-r-handoff/verification/constructive-window/DirectStatement.v"]*2,
        ]
        extra_sources = [
            combinatory/"HornProofEncoding.v", equations, *cut_sources, *limit_sources, *margin_sources, *numeric_sources, *readback_sources, *ground_sources, *calibration_sources, *resource_sources, *stock_sources, *range_sources, *binder_sources, *input_bound_sources, *polynomial_sources,
            repo/"theories/Syntax.v", sc/"ArithmeticDoubleTowerDomain.v", tower_reading,
            window/"Ladder.v", window/"Order.v", window/"Fold.v", window/"Search.v", window/"GroundTerms.v",
            constructive/"Rules.v",
        ]

    entries, marks, expected = collect(article, sources, extra_sources, args.updated)
    files = checked_files(entries, args.updated)
    if args.build_dir:
        write_sources(args.build_dir, entries, marks, expected, files, args.updated)
    print(f"{len(sources)} verbatim Rocq extracts checked; "
          f"{sum(expected.values())} badges for {len(entries)} source declarations.")
