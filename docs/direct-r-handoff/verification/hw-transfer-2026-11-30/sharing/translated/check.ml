module H = Hw_checker
module F = Fold

(* The table supplies constructor lookup only. It cannot manufacture an ID
   when the native translation asks for a missing node. *)
type node =
  | Var of int | Fn0 of int | Fn1 of int * int | Fn2 of int * int * int
  | Eq of int * int | Rel1 of int * int | Rel2 of int * int * int
  | Rel3 of int * int * int * int | Imp of int * int | Not of int | All of int

let parse = function
  | "var",[i] -> Var i | "fn0",[f] -> Fn0 f
  | "fn1",[f;a] -> Fn1 (f,a) | "fn2",[f;a;b] -> Fn2 (f,a,b)
  | "eq",[a;b] -> Eq (a,b) | "rel1",[r;a] -> Rel1 (r,a)
  | "rel2",[r;a;b] -> Rel2 (r,a,b) | "rel3",[r;a;b;c] -> Rel3 (r,a,b,c)
  | "imp",[a;b] -> Imp (a,b) | "not",[a] -> Not a | "all",[a] -> All a
  | _ -> failwith "invalid structural row"

let table mode =
  let chan = open_in (mode ^ ".dag") in
  let ids = Hashtbl.create 300000 in
  let rec rows acc =
    let n = Hashtbl.length ids in
    match String.split_on_char ' ' (input_line chan) with
    | ["root";name;r] ->
        assert (name=mode && int_of_string r=n-1);
        (match input_line chan with exception End_of_file -> () | _ -> failwith "trailing row");
        Array.of_list (List.rev acc),n-1
    | tag::fields ->
        let key = parse (tag,List.map int_of_string fields) in
        assert (n<1000000 && not (Hashtbl.mem ids key));
        Hashtbl.add ids key n; rows (key::acc)
    | [] -> failwith "empty row"
  in
  let data,root = Fun.protect ~finally:(fun () -> close_in chan) (fun () -> rows []) in
  ids,data,root

let rec nat i = if i=0 then H.O else H.S (nat (i-1))
let rec number acc = function H.O -> acc | H.S n -> number (acc+1) n
let num = number 0
let variable = function F.Var0 i -> H.Var (nat i) | _ -> failwith "non-variable source"
let native_atom = function
  | F.Eq0 (a,b) -> H.Eq (variable a,variable b)
  | F.Rel1 (r,a) -> H.Rel1 (nat r,variable a)
  | F.Rel2 (r,a,b) -> H.Rel2 (nat r,variable a,variable b)
  | F.Rel3 (r,a,b,c) -> H.Rel3 (nat r,variable a,variable b,variable c)
  | _ -> failwith "unexpected compound atom"

let verify mode domain translation =
  let ids,rows,root = table mode in
  let seen = Array.make (Array.length rows) false in
  let lookup key = let id = Hashtbl.find ids key in seen.(id) <- true; id in
  let rec term = function
    | H.Var i -> lookup (Var (num i))
    | H.Fn0 k -> lookup (Fn0 (num k))
    | H.Fn1 (k,a) -> lookup (Fn1 (num k,term a))
    | H.Fn2 (k,a,b) -> lookup (Fn2 (num k,term a,term b))
  and form = function
    | H.Eq (a,b) -> lookup (Eq (term a,term b))
    | H.Rel1 (r,a) -> lookup (Rel1 (num r,term a))
    | H.Rel2 (r,a,b) -> lookup (Rel2 (num r,term a,term b))
    | H.Rel3 (r,a,b,c) -> lookup (Rel3 (num r,term a,term b,term c))
    | H.Imp (a,b) -> lookup (Imp (form a,form b))
    | H.Not a -> lookup (Not (form a))
    | H.All a -> lookup (All (form a))
  in
  let guard = form domain in
  let atoms = Hashtbl.create 512 in
  let atom p = match Hashtbl.find_opt atoms p with
    | Some i -> i
    | None ->
        let i = form (translation (native_atom p)) in
        Hashtbl.add atoms p i; i
  in
  let imp a b = lookup (Imp (a,b)) and neg p = lookup (Not p) in
  let univ p = lookup (All (imp guard p)) in
  let expected () = F.sentence atom neg imp univ Input.ArithmeticCheckerArithmetization.coq_A in
  assert (expected () = root && Array.for_all Fun.id seen);
  Printf.printf "%s native root %d, %d/%d structural nodes, %d distinct native atom translations\n%!"
    mode root (Array.length rows) (Hashtbl.length ids) (Hashtbl.length atoms);
  (* Swapping the outer domain and body preserves all occurrence counts. *)
  let body = match rows.(root) with All i -> i | _ -> failwith "expected universal" in
  let a,b = match rows.(body) with Imp (a,b) -> a,b | _ -> failwith "expected guard" in
  assert (a=guard && a<>b);
  Hashtbl.remove ids (Imp (a,b));
  assert (not (Hashtbl.mem ids (Imp (b,a))));
  Hashtbl.add ids (Imp (b,a)) body;
  (match expected () with
   | exception Not_found -> Printf.printf "%s reversed outer implication rejected\n%!" mode
   | _ -> failwith "accepted swapped operands")

let () =
  verify "NAT0" (H.full_nat_interpretation H.O).H.interp_domain (H.full_nat_translation H.O);
  verify "DoubleS" (H.ea_arithmetic_interpretation H.double_superexp_cut_template).H.interp_domain
    H.ea_double_superexp_translation
