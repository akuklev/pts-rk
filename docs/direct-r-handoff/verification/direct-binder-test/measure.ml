open Pilot
let rec digits n = if n=0 then 0 else 1 + digits ((n-1)/255)
let rec bytes = function
| Coq__UU1d4e4_ rank -> 2 + digits rank
| Var _ -> 5
| Coq__UU03a0_ (l,r) | Lam(l,r) | App(l,r) -> 1 + bytes l + bytes r
let () = let t,k = sample 16 in Printf.printf "%d %d\n" (bytes t) (bytes k)
