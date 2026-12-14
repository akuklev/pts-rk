module H = Hw_checker
let rec nat = function H.O -> 0 | H.S n -> 1 + nat n
let ids = Hashtbl.create 4096
let visits = ref 0
let intern tag fields =
  incr visits; if !visits > 5_000_000 then failwith "template traversal limit";
  match Hashtbl.find_opt ids (tag,fields) with Some n -> n | None ->
    let n = Hashtbl.length ids in if n >= 100_000 then failwith "template DAG limit";
    Hashtbl.add ids (tag,fields) n;
    Printf.printf "%s" tag; List.iter (Printf.printf " %d") fields; print_newline (); n
let rec term = function
  | H.Var x -> intern "var" [nat x] | H.Fn0 f -> intern "fn0" [nat f]
  | H.Fn1 (f,x) -> intern "fn1" [nat f;term x]
  | H.Fn2 (f,x,y) -> intern "fn2" [nat f;term x;term y]
let rec form = function
  | H.Eq (a,b) -> intern "eq" [term a;term b]
  | H.Rel1 (r,a) -> intern "rel1" [nat r;term a]
  | H.Rel2 (r,a,b) -> intern "rel2" [nat r;term a;term b]
  | H.Rel3 (r,a,b,c) -> intern "rel3" [nat r;term a;term b;term c]
  | H.Imp (a,b) -> intern "imp" [form a;form b]
  | H.Not a -> intern "not" [form a] | H.All a -> intern "all" [form a]
let profile name i =
  List.iter (fun (k,t) -> let id = form t in Printf.printf "root %s %s %d\n" name k id)
    ["domain",i.H.interp_domain; "zero",i.H.interp_zero; "order",i.H.interp_order;
     "succ",i.H.interp_succ; "exp",i.H.interp_exp; "add",i.H.interp_add; "mul",i.H.interp_mul]
let () = profile "DoubleS" (H.ea_arithmetic_interpretation H.double_superexp_cut_template);
         profile "NAT0" (H.full_nat_interpretation H.O)
