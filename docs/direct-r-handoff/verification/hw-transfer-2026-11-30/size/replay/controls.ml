(* Count actual small translated objects through both shipped serializers. *)
module H = Hw_checker
module IO = Certificate_io
let rec n i = if i=0 then H.O else H.S (n (i-1))
let rec shape = function
  | H.Atom a -> 1,0,1+List.length (H.nat_bits a)
  | H.Fork (a,b) -> let x,h,k=shape a and y,j,l=shape b in 1+x+y,1+max h j,1+k+l
let rec sexp = function
  | IO.Atom s -> 1,0,String.length s
  | IO.List xs ->
      List.fold_left (fun (nodes,depth,bytes) x -> let n,d,b=sexp x in
        nodes+n,max depth (1+d),bytes+b) (1,0,2+max 0 (List.length xs-1)) xs
let count name mode p =
  let t=H.enc_formula p in
  let nodes, depth, bits=shape t and sx,sd,bytes=sexp (IO.formula_sexp p) in
  if nodes<3000 then assert (bits=List.length (H.tree_bits t));
  Printf.printf "%s %s %d %d %d %d %d %d\n" name mode nodes depth bits sx sd (bytes+1)
let () =
  let v i=H.Var(n i) in
  let roots=[H.Eq(v 9,v 99);H.Rel1(n 0,v 9);H.Rel2(n 0,v 9,v 99);H.Rel2(n 1,v 9,v 99);
    H.Rel2(n 2,v 9,v 99);H.Rel3(n 0,v 9,v 99,v 128);H.Rel3(n 1,v 9,v 99,v 128)] in
  List.iteri (fun i atom ->
    let p=H.All (H.Imp(atom,H.Not atom)) in
    List.iter (fun (name,x) -> count (string_of_int i) name x)
     ["encoded_C",p;"DoubleS",H.ea_double_superexp_translation p;"NAT0",H.full_nat_translation H.O p]) roots;
  List.iter (fun (name,path) ->
    let theory,lines,target=IO.read_proof path in
    let packet={H.packet_theory=theory;H.packet_target=target;H.packet_proof=lines} in
    let _,_,bits=shape (H.enc_packet packet) in
    Printf.printf "sample %s %d %d %d\n" name (List.length lines)
      ((bits+1+7)/8) (in_channel_length (open_in_bin path)))
  ["EA",Sys.argv.(1);"H",Sys.argv.(2)]
