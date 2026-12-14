let rec trees n =
  if n = 0 then [Pilot.Tip]
  else List.concat_map (fun left ->
    List.concat_map (fun l -> List.map (fun r -> Pilot.Fork (l,r)) (trees (n-1-left))) (trees left))
    (List.init n Fun.id)

let () =
  let words = List.concat_map trees (List.init 6 Fun.id) in
  List.iter (fun w -> assert (Pilot.probe w)) words;
  for n = 0 to 64 do assert (Pilot.alias_check n) done;
  let bits, parsed = Pilot.specimen () in
  assert (bits = 66961 && parsed);
  Printf.printf "{\"arbitrary_words\":%d,\"singleton_inputs\":65,\"source_bits\":%d,\"parsed\":%b}\n"
    (List.length words) bits parsed
