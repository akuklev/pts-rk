let () =
  let _alarm = Gc.create_alarm (fun () -> if (Gc.quick_stat ()).heap_words > 32_000_000 then (prerr_endline "OCaml heap limit"; exit 75)) in
  let mode = Sys.argv.(1) in
  let r = int_of_string Sys.argv.(2) in
  let start = Sys.time () in
  let table = if mode = "arithmetic" then Slice.arithmetic_table else Slice.physical_table in
  let t = table 0 in
  Printf.printf "rows=%d build_cpu=%.6f\n%!" (List.length t) (Sys.time () -. start);
  let evaluate = if mode = "screened-schema" then Slice.measure_filtered else Slice.measure in
  let result = evaluate (fun _ -> t) r in
  Printf.printf "range=%d result=%b total_cpu=%.6f\n%!" r result (Sys.time () -. start)
