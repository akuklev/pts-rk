"""Memoize the extracted structural fold within a single interpretation."""
from pathlib import Path
p = Path("fold.ml")
text = p.read_text()
head = "let rec image leaf neg arr univ p slot anchor ="
begin,body = text.split(head)
body,end = body.split("(** val sentence :")
assert body.rstrip().endswith("    p")
# All entry calls use identity and anchor 0. Each child under a binder
# lifts slot and increments anchor, hence the depth determines slot.
body = body.replace("image leaf neg arr univ", "visit")
p.write_text(begin + """let image leaf neg arr univ =
  let cache = Hashtbl.create 65536 in
  let rec visit p slot anchor =
    match Hashtbl.find_opt cache (p,anchor) with
    | Some id -> id
    | None -> let id =
""" + body + """ in Hashtbl.add cache (p,anchor) id; id
  in visit

(** val sentence :""" + end)
