let time f r n =
  Gc.full_major ();
  let start = Sys.time () in
  if not (f r n) then failwith "rejected the arithmetic ledger";
  Sys.time () -. start

let () =
  print_endline "range,rounds,wires,repeat,raw_cpu_s,shared_cpu_s";
  List.iter (fun (r,n) ->
    for rep = 1 to 5 do
      let raw, shared =
        if rep mod 2 = 1 then
          let a = time Ledger_bench.raw_bench r n in
          a, time Ledger_bench.share_bench r n
        else
          let b = time Ledger_bench.share_bench r n in
          time Ledger_bench.raw_bench r n, b
      in
      Printf.printf "%d,%d,%d,%d,%.6f,%.6f\n%!" r n (2*n+1) rep raw shared
    done) [31,128; 127,512; 511,1024]
