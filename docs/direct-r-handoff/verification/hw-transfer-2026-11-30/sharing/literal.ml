(* Ordinary extracted Hw variables in the reader's unary-natural datatype. *)
module C = Consistency_target_sharing
let rec nat i = if i = 0 then C.O else C.S (nat (i-1))
let v i = C.Var (nat i)
let eq (i,j) = C.Eq (v i,v j)
let rel1 (r,i) = C.Rel1 (nat r,v i)
let rel2 (r,i,j) = C.Rel2 (nat r,v i,v j)
let rel3 (r,i,j,k) = C.Rel3 (nat r,v i,v j,v k)
