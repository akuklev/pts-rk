module C = Consistency_target_sharing
let () =
  let root,free = Render.all (Render.all (Render.neg
    (Reference.matrix Input.ArithmeticCheckerArithmetization.coq_A Fun.id 0))) in
  assert (free = []);
  let path = "encoded-C.cts" in
  Alpha.dump_alpha path root;
  let plan,count = Reader.read path false in
  Printf.printf "read %d rows, closed root %d\n%!" count root;
  let literal = Expected.literal_sentence Input.ArithmeticCheckerArithmetization.coq_A in
  let check corrupt candidate =
    let started = Sys.time () in
    let matched = C.cts_matches [] candidate literal in
    Printf.printf "capture_mutation=%b matches=%b checker_cpu_seconds=%.3f\n%!"
      corrupt matched (Sys.time () -. started);
    if matched = corrupt then failwith "unexpected syntax comparison"
  in
  check true (fst (Reader.read path true));
  check false plan
