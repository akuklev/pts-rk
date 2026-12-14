(* Emit Hw's support-normalized rows directly from matrix constructors. *)
type t = int * int list
let eq (a,b) = Alpha.alpha_atom 0 [a;b]
let rel1 (r,a) = assert (r=0); Alpha.alpha_atom 1 [a]
let rel2 (r,a,b) = assert (r>=0 && r<=2); Alpha.alpha_atom (2+r) [a;b]
let rel3 (r,a,b,c) = assert (r>=0 && r<=1); Alpha.alpha_atom (5+r) [a;b;c]
let neg (id,free) = Alpha.alpha_intern free (Alpha.ANot id)
let all (id,free) =
  let used = List.mem 0 free in
  let outer = List.filter_map (fun i -> if i=0 then None else Some (i-1)) free in
  Alpha.alpha_intern outer (Alpha.AAll (id,used))
let imp ((left,fl),(right,fr)) =
  let free = List.sort_uniq compare (fl @ fr) in
  let positions = List.map (Alpha.position free) in
  Alpha.alpha_intern free (Alpha.AImp (left,positions fl,right,positions fr))
