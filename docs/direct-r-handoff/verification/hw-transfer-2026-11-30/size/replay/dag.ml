(* An integer is an interned EA term. Every parent stores every child slot. *)
type node = Var of int | Zero | Succ of int | Add of int * int | Mul of int * int | Exp of int
let limit = 100_000
let nodes = Array.make limit Zero
let bounds = Array.make limit 0
let ids = Hashtbl.create 4096
let intern n =
  match Hashtbl.find_opt ids n with Some i -> i | None ->
    let i = Hashtbl.length ids in
    if i >= limit then failwith "term DAG budget";
    Hashtbl.add ids n i; nodes.(i) <- n;
    bounds.(i) <- (match n with Var k -> k+1 | Zero -> 0 | Succ a | Exp a -> bounds.(a)
      | Add (a,b) | Mul (a,b) -> max bounds.(a) bounds.(b)); i
let var n = intern (Var n)
let zero = intern Zero
let succ a = intern (Succ a)
let add (a,b) = intern (Add (a,b))
let mul (a,b) = intern (Mul (a,b))
let exp a = intern (Exp a)
let bound i = bounds.(i)
let rename f root =
  let memo = Hashtbl.create 64 in
  let rec visit i = match Hashtbl.find_opt memo i with Some j -> j | None ->
    let j = match nodes.(i) with
      | Var k -> var (f k) | Zero -> zero | Succ a -> succ (visit a) | Exp a -> exp (visit a)
      | Add (a,b) -> add (visit a,visit b) | Mul (a,b) -> mul (visit a,visit b) in
    Hashtbl.add memo i j; j in
  visit root
