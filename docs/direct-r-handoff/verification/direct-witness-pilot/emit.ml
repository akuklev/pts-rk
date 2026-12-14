(* Encode the tag/value stream extracted from the scoped Rocq AST. *)
let rec digits n acc =
  if n = 0 then acc else digits ((n-1)/255) ((1+(n-1) mod 255)::acc)

let rec term out = function
  | 0::rank::tail ->
    output_byte out 0; List.iter (output_byte out) (digits rank []); output_byte out 0; tail
  | 1::i::tail ->
    if i < 0 || i > 0xffffffff then failwith "wire index";
    output_byte out 1;
    for byte=0 to 3 do output_byte out ((i lsr (8*byte)) land 255) done; tail
  | ((2|3|4) as tag)::tail ->
    output_byte out tag; term out (term out tail)
  | _ -> failwith "incomplete original term"

(* Read the file back and compare the actual decoded tags, ranks and
   indices to the stream supplied by Rocq, including the term boundary. *)
let rec rank ch n =
  match input_byte ch with 0 -> n | d -> rank ch (255*n + d)

let rec read ch expected =
  let tag = input_byte ch in
  match tag, expected with
  | 0, 0::r::rest when rank ch 0 = r -> rest
  | 1, 1::i::rest ->
    let index = ref 0 in
    for byte=0 to 3 do
      index := !index lor (input_byte ch lsl (8*byte))
    done;
    if i <> !index then failwith "variable readback";
    rest
  | (2|3|4), op::rest when op=tag -> read ch (read ch rest)
  | _ -> failwith "term readback"

let () =
  let id = int_of_string Sys.argv.(1) in
  let out = open_out_bin Sys.argv.(2) in
  let stream = Pilot.stream id in
  let classifier = term out stream in
  let subject_bytes = pos_out out in
  if term out classifier <> [] then failwith "trailing input";
  Printf.printf "%d %d\n" subject_bytes (pos_out out-subject_bytes);
  close_out out;
  let ch = open_in_bin Sys.argv.(2) in
  let rest = read ch stream in
  if pos_in ch <> subject_bytes then failwith "classifier offset";
  if read ch rest <> [] || pos_in ch <> in_channel_length ch then failwith "pair readback";
  close_in ch
