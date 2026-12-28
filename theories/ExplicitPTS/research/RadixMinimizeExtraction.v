(** Optional OCaml indexes for the finite, first-order alphabets.
    Import this file only for extraction. No proof imports these directives.
    For instance, extract [RadixPhysicalVerification.compiled] and keep
    its [net] and [alphabet] together for the lifetime of the checker.

    Symbols contain only constructor data. Structural equality therefore
    implements the catalog decision procedure. The key table still uses
    the supplied decision procedure, including exact graph equality.
    Hash collisions never determine a merge. *)
From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From PTSrk.ExplicitPTS.research Require RadixPhysicalVerification
  RadixMinimize RadixPartitionRefinement RadixGenerate RadixDispatch.

Extract Constant RadixPhysicalVerification.symbol_eq => "(fun _ _ -> (=))".

(** Equality is obtained separately from the compact catalog. Its
    enumeration is used only in the termination proof. *)
Extract Constant RadixPhysicalVerification.compact_eq => "(fun _ -> (=))".

(** [nodup] keeps the last occurrence. Traverse the candidates in
    reverse order, seeding the index with the earlier batches. *)
Extract Constant RadixGenerate.fresh_labels =>
"(fun (type k) (equal : k -> k -> bool) seen candidates ->
  let module Keys = Hashtbl.Make(struct
    type t = k
    let hash x = Hashtbl.hash_param 400 1000 x
    let equal = equal
  end) in
  let table = Keys.create (Stdlib.List.length seen) in
  Stdlib.List.iter (fun k -> Keys.replace table k ()) seen;
  Stdlib.List.fold_left (fun acc k ->
    if Keys.mem table k then acc
    else (Keys.add table k (); k :: acc)) [] (Stdlib.List.rev candidates))".

(** All rule, graph and refinement operations still come from Rocq. *)
Extract Constant RadixPartitionRefinement.index =>
"(fun (type k) (equal : k -> k -> bool) entries ->
  let module Keys = Hashtbl.Make(struct
    type t = k
    let hash x = Hashtbl.hash_param 400 1000 x
    let equal = equal
  end) in
  let table = Keys.create (Stdlib.List.length entries) in
  Stdlib.List.iter (fun (k,v) ->
    if not (Keys.mem table k) then Keys.add table k v) entries;
  Keys.find_opt table)".

(** These three representations are optional. [vector] resolves a code
    to its symbol. [shifts] stores one unsigned 16-bit offset per negative
    code. [slots] implements bounded, first-occurrence lookup for the
    first-order replacement graphs. It shares equal graphs and uses a
    32-bit word per slot (owner above 13 bits of graph index, zero vacant).
    The ordinary versions handle values outside the packed ranges. *)
Extract Constant RadixDispatch.vector =>
"(fun d xs ->
  let a = Array.of_list xs in
  fun i -> if i < Array.length a then a.(i) else d)".

Extract Constant RadixDispatch.shifts =>
"(fun cut offsets ->
  let n = Stdlib.List.length offsets in
  if Stdlib.List.for_all (fun x -> x < 65536) offsets then (
    let a = Bytes.create (2*n) in
    Stdlib.List.iteri (fun i x -> Bytes.set_uint16_le a (2*i) x) offsets;
    fun s ->
      let i = Stdlib.max 0 (s-cut) in
      if i < n then Bytes.get_uint16_le a (2*i) else 0)
  else
    let a = Array.of_list offsets in
    fun s ->
      let i = Stdlib.max 0 (s-cut) in
      if i < n then a.(i) else 0)".

Extract Constant RadixDispatch.slots =>
"(fun span entries ->
  let fallback () =
    let table = Hashtbl.create (Stdlib.List.length entries) in
    Stdlib.List.iter (fun (i,v) ->
      if i < span && not (Hashtbl.mem table i) then Hashtbl.add table i v) entries;
    Hashtbl.find_opt table in
  if Sys.int_size < 63 || span > 1048576 then fallback () else
  try
    let ids = Hashtbl.create 8192 and graphs = ref [] in
    let words = Bytes.make (4*span) (Char.chr 0) in
    Stdlib.List.iter (fun (i,(owner,g)) ->
      if i < span && Bytes.get_int32_le words (4*i) = Int32.zero then (
        if owner = 0 || owner >= 524288 then raise Exit;
        let id = match Hashtbl.find_opt ids g with
        | Some j -> j
        | None ->
          let j = Hashtbl.length ids in
          if j >= 8192 then raise Exit;
          Hashtbl.add ids g j;
          graphs := g :: !graphs; j in
        Bytes.set_int32_le words (4*i) (Int32.of_int ((owner lsl 13) lor id)))) entries;
    let dict = Array.of_list (Stdlib.List.rev !graphs) in
    fun i ->
      if i >= span then None else
      let v = Int32.to_int (Bytes.get_int32_le words (4*i)) in
      if v = 0 then None else Some ((v lsr 13) land 524287,dict.(v land 8191))
  with Exit -> fallback ())".
