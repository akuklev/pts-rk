"""Prepare the native reader and writer in the scratch build directory."""
from pathlib import Path
import shutil
import sys

ocaml = Path(sys.argv[1]) / "ocaml"
for name in ("consistency_target_sharing.ml", "consistency_target_sharing.mli"):
    shutil.copyfile(ocaml / name, name)
reader = (ocaml / "consistency_target_sharing_io.ml").read_text()
Path("reader.ml").write_text(reader[:reader.index("let write_formula")])
metrics = (ocaml / "consistency_target_metrics.ml").read_text()
Path("alpha.ml").write_text(metrics[metrics.index("type alpha_node"):metrics.index("let rec alpha_fold")]
                            + metrics[metrics.index("let dump_alpha"):metrics.index("let () =",metrics.index("let dump_alpha"))])
# Cache only this root's matrix calls. At anchor d, slot is up_ren^d id.
for filename in ("reference.ml", "expected.ml"):
    path = Path(filename)
    reference = path.read_text()
    start = "let rec matrix p slot anchor ="
    assert reference.count(start) == 1
    before, body = reference.split(start)
    end = body.index("\n    p\n") + len("\n    p\n")
    path.write_text(before + "let matrix_cache = Hashtbl.create 4096\n" +
        start + """
  match Hashtbl.find_opt matrix_cache (p,anchor) with
  | Some v -> v
  | None -> let v =
""" + body[:end] + " in Hashtbl.add matrix_cache (p,anchor) v; v\n" + body[end:])
