open Input.ArithmeticTraceSyntax
let () =
  for i = 0 to Hashtbl.length Dag.ids - 1 do
    let k, xs = match Dag.nodes.(i) with
      | Dag.Var k -> "var",[k] | Dag.Zero -> "zero",[] | Dag.Succ a -> "succ",[a]
      | Dag.Exp a -> "exp",[a] | Dag.Add (a,b) -> "add",[a;b] | Dag.Mul (a,b) -> "mul",[a;b] in
    Printf.printf "t %s" k; List.iter (Printf.printf " %d") xs; print_newline ()
  done;
  let rec dump = function
    | TEq (a,b) -> Printf.printf "eq %d %d\n" a b | TLe (a,b) -> Printf.printf "le %d %d\n" a b
    | TFalse -> print_endline "false" | TAnd (a,b) -> print_endline "and"; dump a; dump b
    | TOr (a,b) -> print_endline "or"; dump a; dump b
    | TAll (i,a) -> Printf.printf "all %d\n" i; dump a | TEx a -> print_endline "ex"; dump a in
  dump Input.input_trace
