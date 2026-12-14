(* Stream the converter's canonical target1 layout one ordinary proof-lines
   binding at a time. All rule checks run in the extracted verify_for. *)
module C = Hw_checker
module R = Lines_reader
module IO = Certificate_io

let p = 305756
let identity = p + 1
let formula_count = 305606

let rec int_id = function
  | C.XH -> 1
  | C.XO n -> 2 * int_id n
  | C.XI n -> 2 * int_id n + 1
let rec int_nat = function C.O -> 0 | C.S n -> 1 + int_nat n

(* Intern the binary representation of the IDs themselves. The entire target
   uses IDs at most p; the five-line identity needs six additional IDs. *)
let ids = Array.make (p + 7) C.XH
let () = for n = 2 to Array.length ids - 1 do
  ids.(n) <- if n land 1 = 0 then C.XO ids.(n lsr 1) else C.XI ids.(n lsr 1)
done
let intern id =
  let n = int_id id in
  if n < 1 || n > p then failwith "formula ID outside the target";
  ids.(n)

let read_prefix path =
  let input = open_in_bin path in
  Fun.protect ~finally:(fun () -> close_in input) (fun () ->
    if input_line input <> Printf.sprintf "(target1 H %d (" p then failwith "caller header";
    let rec loop rev last count =
      match input_line input with
      | "))" ->
          if count <> formula_count || last <> p then failwith "incomplete target";
          (match input_line input with exception End_of_file -> rev | _ -> failwith "trailing data")
      | text ->
          if count >= formula_count || String.length text > 128 then failwith "oversized target";
          let i, node = R.binding (IO.parse_sexp text) in
          let index = int_id i in
          if index <= last || index > p then failwith "unordered target ID";
          let node = match node with
            | C.ImpIds (a,b) -> C.ImpIds (intern a,intern b)
            | C.AllId a -> C.AllId (intern a)
            | C.NotId a -> C.NotId (intern a)
            | C.Leaf0 (C.Eq _ | C.Rel2 _) -> node
            | C.Leaf0 _ -> failwith "unexpected literal in the NAT0 formula table"
          in loop ((ids.(index),node)::rev) index (count+1)
    in loop [] 0 0)

let entry db i = match C.Table.find i db with
  | Some e -> e | None -> failwith "absent ID in built table"

let inspect reverse output =
  let prefix = List.rev reverse in
  let db = match C.build C.TH prefix with Some db -> db | None -> failwith "invalid TH prefix" in
  let root = entry db ids.(p) in
  if not root.C.language then failwith "original TH language check failed";
  let variable = function C.Var n -> int_nat n | _ -> failwith "non-variable target term" in
  let channel = open_out_bin output in
  let edge i child =
    if (entry db i).C.tree0 != child then failwith "tree/shape edge mismatch";
    int_id i
  in
  Fun.protect ~finally:(fun () -> close_out channel) (fun () ->
    List.iter (fun (i,_) ->
      let e = entry db i and n = int_id i in
      match e.C.shape, e.C.tree0 with
      | C.Leaf0 _, C.Eq (a,b) -> Printf.fprintf channel "%d eq %d %d\n" n (variable a) (variable b)
      | C.Leaf0 _, C.Rel2 (r,a,b) ->
          Printf.fprintf channel "%d rel2 %d %d %d\n" n (int_nat r) (variable a) (variable b)
      | C.ImpIds (a,b), C.Imp (x,y) ->
          Printf.fprintf channel "%d imp %d %d\n" n (edge a x) (edge b y)
      | C.NotId a, C.Not x -> Printf.fprintf channel "%d not %d\n" n (edge a x)
      | C.AllId a, C.All x -> Printf.fprintf channel "%d all %d\n" n (edge a x)
      | _ -> failwith "constructor mismatch in built tree") prefix);
  Printf.printf "root=%d formula_entries=%d theory=TH original_formula_wf=%b\n" p
    (List.length prefix) root.C.language

let verdict name expected result =
  Printf.printf "%s %s\n%!" name (if result then "ACCEPT" else "REJECT");
  if result <> expected then failwith ("unexpected verdict for " ^ name)

let stress reverse filename =
  let extra, rows = R.read_lines filename in
  let pp = ids.(identity), C.ImpIds (ids.(p),ids.(p)) in
  let prefix = List.rev (pp::reverse) in
  let verify root lines = C.verify_for C.TH prefix ids.(root) extra lines in
  verdict "identity" true (verify identity rows);
  verdict "same-certificate-at-P" false (verify p rows);
  let forged = match List.rev rows with
    | last :: rest when int_id last.C.conclusion = identity ->
        List.rev ({last with C.conclusion=ids.(p)}::rest)
    | _ -> failwith "unexpected last claim" in
  verdict "MP-claiming-P" false (verify p forged);
  (* The exact bare caller target. Move just the identity formula definition
     from the end of the caller prefix to the beginning of proof syntax. *)
  verdict "bare-P" false (C.verify_for C.TH (List.rev reverse) ids.(p) (pp::extra) rows);
  Printf.printf "proof_lines=%d proof_only_nodes=%d\n" (List.length rows) (List.length extra)

let () =
  try match Array.to_list Sys.argv with
    | [_; "inspect"; path; output] -> inspect (read_prefix path) output
    | [_; "stress"; path; lines] -> stress (read_prefix path) lines
    | [_; "check"; path; lines] ->
        let prefix = List.rev (read_prefix path) in
        let extra,rows = R.read_lines lines in
        if C.verify_for C.TH prefix ids.(p) extra rows then print_endline "ACCEPT"
        else (print_endline "REJECT"; exit 1)
    | _ -> failwith "usage: check inspect TARGET READBACK | stress TARGET IDENTITY_LINES | check TARGET LINES"
  with Failure msg | Sys_error msg | IO.Input_error msg -> prerr_endline msg; exit 2
