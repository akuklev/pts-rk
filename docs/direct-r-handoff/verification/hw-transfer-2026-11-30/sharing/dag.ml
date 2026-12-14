(* Hash-cons the original PTS predicate constructors during extraction. *)
type atom = Eq of int * int | Le of int * int | Zero of int | Succ of int * int
  | Add of int * int * int | Mul of int * int * int | Exp of int * int
type t = int
type view = Atom of atom | Bot | Imp of t * t | And of t * t | Or of t * t
  | All of int * t | Ex of int * t
let ids = Hashtbl.create 4096
let nodes = Hashtbl.create 4096
let intern v = match Hashtbl.find_opt ids v with
  | Some id -> id
  | None -> let id = Hashtbl.length ids in
      Hashtbl.add ids v id; Hashtbl.add nodes id v; id
let atom a = intern (Atom a)
let bot = intern Bot
let imp (a,b) = intern (Imp (a,b))
let conj (a,b) = intern (And (a,b))
let disj (a,b) = intern (Or (a,b))
let all (i,p) = intern (All (i,p))
let ex (i,p) = intern (Ex (i,p))
let case atom bot imp conj disj all ex p = match Hashtbl.find nodes p with
  | Atom a -> atom a | Bot -> bot () | Imp (a,b) -> imp a b
  | And (a,b) -> conj a b | Or (a,b) -> disj a b
  | All (i,p) -> all i p | Ex (i,p) -> ex i p
