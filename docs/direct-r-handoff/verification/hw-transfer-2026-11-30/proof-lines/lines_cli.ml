(* File adapter. The shared decision procedure is extracted verify_for.
   Certificate_io is the byte-for-byte bundled parser for literal payloads. *)
module C = Hw_checker
module IO = Certificate_io
open IO

let decimal x = Atom (string_of_int x)

let id = function
  | Atom s when String.length s > 0 && String.for_all (fun c -> c >= '0' && c <= '9') s ->
      (match int_of_string_opt s with
       | Some n when n > 0 ->
           let rec binary i =
             if i = 1 then C.XH else if i land 1 = 1 then C.XI (binary (i lsr 1))
             else C.XO (binary (i lsr 1))
           in binary n
       | _ -> fail "expected a positive ID within the machine integer range")
  | _ -> fail "expected a decimal ID"

let node = function
  | List [Atom "leaf"; p] -> C.Leaf0 (formula p)
  | List [Atom "imp"; a; b] -> C.ImpIds (id a, id b)
  | List [Atom "not"; a] -> C.NotId (id a)
  | List [Atom "all"; a] -> C.AllId (id a)
  | _ -> fail "invalid shared formula node"

let binding = function
  | List [i; n] -> id i, node n
  | _ -> fail "expected a formula ID and node"

let rule = function
  | List [Atom "mp"; i; j] -> C.ByMP (id i, id j)
  | List [Atom "gen"; i] -> C.ByGen (id i)
  | List [Atom "k"; p; q] -> C.ByAx (C.Schema (C.K (id p, id q)))
  | List [Atom "s"; p; q; r] -> C.ByAx (C.Schema (C.SRule (id p, id q, id r)))
  | List [Atom "c"; p; q] -> C.ByAx (C.Schema (C.Classical (id p, id q)))
  | List [Atom "all_dist"; p; q] -> C.ByAx (C.Schema (C.AllDistribution (id p, id q)))
  | List [Atom "vacuous"; p] -> C.ByAx (C.Vacuous (id p))
  | List [Atom "inst"; p; t] -> C.ByAx (C.InstantiateAt (id p, term t))
  | List [Atom "ea_ind"; p] -> C.ByAx (C.InductionAt (id p))
  | List [Atom "h_sep"; t; p] -> C.ByAx (C.SeparationAt (term t, id p))
  | List [Atom "ax"; a] -> C.ByAx (C.LiteralTag (axiom_tag a))
  | _ -> fail "invalid shared justification"

let row = function
  | List [c; why] -> { C.conclusion = id c; via = rule why }
  | _ -> fail "expected a claim ID and a justification"

let read_target path =
  match parse_sexp (read_file path) with
  | List [Atom "target1"; t; root; List prefix] ->
      theory t, id root, List.rev (List.rev_map binding prefix)
  | _ -> fail "invalid shared target"

let read_lines path =
  match parse_sexp (read_file path) with
  | List [Atom "lines1"; List extra; List rows] ->
      List.rev (List.rev_map binding extra), List.rev (List.rev_map row rows)
  | _ -> fail "invalid shared proof"

let check_files target proof =
  nat_cells := 0;
  let t, root, prefix = read_target target in
  let extra, rows = read_lines proof in
  let ok = C.verify_for t prefix root extra rows in
  Printf.printf "%s prefix=%d extra=%d lines=%d\n"
    (if ok then "ACCEPT" else "REJECT") (List.length prefix) (List.length extra) (List.length rows);
  if not ok then exit 1

(* This small-fixture importer reads existing literal files. A producer for a
   large target can write the two shared files directly. Interning uses exact
   structural keys; a hash collision cannot identify unequal nodes. *)
let pack literal_target literal_proof target_out proof_out =
  let t, proof, claimed = read_proof literal_proof in
  let expected = formula (parse_sexp (read_file literal_target)) in
  if not (C.formula_eqb claimed expected && C.check_proof t proof expected) then
    fail "literal target/ordinary proof check failed";
  let ids = Hashtbl.create 127 and pending = ref [] in
  let rec intern p =
    let op = match p with
      | C.Imp (a,b) -> let i = intern a in let j = intern b in tagged "imp" [i;j]
      | C.Not a -> tagged "not" [intern a]
      | C.All a -> tagged "all" [intern a]
      | leaf -> tagged "leaf" [formula_sexp leaf]
    in
    match Hashtbl.find_opt ids op with
    | Some i -> i
    | None ->
        let i = decimal (1 + Hashtbl.length ids) in
        Hashtbl.add ids op i; pending := List [i;op] :: !pending; i
  in
  let root = intern expected in
  let prefix = List.rev !pending in
  pending := [];
  let ax = function
    | C.LK (p,q) -> tagged "k" [intern p; intern q]
    | C.LS (p,q,r) -> tagged "s" [intern p; intern q; intern r]
    | C.LC (p,q) -> tagged "c" [intern p; intern q]
    | C.LAllDist (p,q) -> tagged "all_dist" [intern p; intern q]
    | C.LVacuous p -> tagged "vacuous" [intern p]
    | C.LInstantiate (p,t) -> tagged "inst" [intern p;term_sexp t]
    | C.EAInd p -> tagged "ea_ind" [intern p]
    | C.HSep (t,p) -> tagged "h_sep" [term_sexp t;intern p]
    | tag -> tagged "ax" [axiom_sexp tag]
  in
  let line l =
    let claim = intern l.C.claim in
    let ref1 n = decimal (1 + int_of_nat n) in
    let why = match l.C.reason with
      | C.Ax a -> ax a
      | C.MP (i,j) -> tagged "mp" [ref1 i;ref1 j]
      | C.Gen i -> tagged "gen" [ref1 i]
    in List [claim; why]
  in
  let rows = List.rev (List.rev_map line proof) in
  let emit path s = write_file path (sexp_string s ^ "\n") in
  emit target_out (tagged "target1" [theory_sexp t;root;List prefix]);
  emit proof_out (tagged "lines1" [List (List.rev !pending);List rows])

(* Compare against the complete original data on manageable literal inputs. *)
let compare_files target shared_proof literal_proof =
  let t, root, prefix = read_target target in
  let extra, rows = read_lines shared_proof in
  let original_theory, ordinary, claimed = read_proof literal_proof in
  let ok =
    t = original_theory && C.verify_for t prefix root extra rows &&
    match C.build t prefix with
    | None -> false
    | Some base ->
        C.formula_eqb (C.value base root) claimed &&
        match C.build_from t base extra with
        | None -> false
        | Some db ->
            let expanded = List.rev (List.rev_map (C.expand_line db) rows) in
            expanded = ordinary && C.check_proof t expanded claimed
  in
  if ok then Printf.printf "AGREE %d original lines and target\n" (List.length rows)
  else (print_endline "DISAGREE"; exit 1)

let () =
  try match Array.to_list Sys.argv with
    | [_;"check";target;proof] -> check_files target proof
    | [_;"compare";target;lines;proof] -> compare_files target lines proof
    | [_;"pack";target;proof;prefix;lines] -> pack target proof prefix lines
    | _ -> fail "usage: proof-lines check TARGET LINES | compare TARGET LINES LITERAL_PROOF | pack LITERAL_TARGET LITERAL_PROOF TARGET LINES"
  with Input_error msg | Sys_error msg -> prerr_endline msg; exit 2
