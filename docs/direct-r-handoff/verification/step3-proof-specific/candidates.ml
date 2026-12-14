(* Use the restored, extracted checker. Bind each candidate to the target
   independently and inspect dependencies only after acceptance. *)
module C = Hw_checker
module IO = Certificate_io

let confirm label expected actual =
  Printf.printf "%s=%b\n%!" label actual;
  if expected <> actual then failwith ("Unexpected verdict for " ^ label)

let assess target name rows goal =
  confirm (name ^ "_own") true (C.check_proof C.TH rows goal);
  confirm (name ^ "_P") false (C.check_proof C.TH rows target);
  let lines = Array.of_list rows in
  let seen = Hashtbl.create 32 and leaves = Hashtbl.create 16 in
  let rec visit depth i =
    if not (Hashtbl.mem seen (depth,i)) then begin
      Hashtbl.add seen (depth,i) ();
      let child d j =
        let n = IO.int_of_nat j in
        if n >= i then failwith "Expected an earlier proof line";
        visit d n in
      match lines.(i).C.reason with
      | C.MP (a,b) -> child depth a; child depth b
      | C.Gen a -> child (depth+1) a
      | C.Ax tag ->
        match IO.axiom_sexp tag with
        | IO.List (IO.Atom label::_) ->
          let key = label,depth in
          Hashtbl.replace leaves key (1 + Option.value (Hashtbl.find_opt leaves key) ~default:0)
        | _ -> failwith "Malformed axiom"
    end in
  visit 0 (Array.length lines - 1);
  Printf.printf "%s lines=%d reached_line_contexts=%d\n" name (Array.length lines) (Hashtbl.length seen);
  Hashtbl.to_seq leaves |> List.of_seq |> List.sort compare |> List.iter
    (fun ((label,depth),count) -> Printf.printf "  %s depth=%d instances=%d\n" label depth count)

let () =
  let theory,root,prefix = Lines_reader.read_target Sys.argv.(1) in
  assert (theory=C.TH);
  let db = Option.get (C.build C.TH prefix) in
  let target = (Option.get (C.Table.find root db)).C.tree0 in
  let theory,example,goal = IO.read_proof Sys.argv.(2) in
  assert (theory=C.TH);
  assess target "shipped_successor" example goal;
  let tag = C.HV (C.Var C.O,C.Var (C.S C.O)) in
  let law = Option.get (C.axiom_formula C.TH tag) in
  let once = C.All law in
  let twice = C.All once in
  assess target "hierarchy" [{C.claim=law;reason=C.Ax tag};
    {C.claim=once;reason=C.Gen C.O}; {C.claim=twice;reason=C.Gen (C.S C.O)}] twice

(* Export the original extracted formula. Formula and term IDs share the
   child-before-parent convention of the saved P table. *)
let () =
  let out = open_out Sys.argv.(3) and next = ref 0 in
  let emit fmt = Printf.ksprintf (fun s ->
    Printf.fprintf out "%s\n" s; let id = !next in incr next; id) fmt in
  let rec term = function
    | C.Var i -> emit "var %d" (IO.int_of_nat i)
    | C.Fn1 (C.O,t) -> emit "fn1 0 %d" (term t)
    | _ -> failwith "Unhandled hierarchy term" in
  let rec formula = function
    | C.Rel2 (C.O,s,t) -> let a = term s in emit "rel2 0 %d %d" a (term t)
    | C.Eq (s,t) -> let a = term s in emit "eq %d %d" a (term t)
    | C.Not p -> emit "not %d" (formula p)
    | C.Imp (p,q) -> let a = formula p in emit "imp %d %d" a (formula q)
    | C.All p -> emit "all %d" (formula p)
    | _ -> failwith "Unhandled hierarchy formula" in
  let law = C.hierarchy_formula (C.Var C.O) (C.Var (C.S C.O)) in
  let root = formula (C.All (C.All law)) in
  Printf.fprintf out "root HV %d\n" root; close_out out
