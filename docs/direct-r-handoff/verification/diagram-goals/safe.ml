let add a b =
  if a > max_int - b then failwith "sum exceeds benchmark integer representation";
  a + b

let mul a b =
  if b <> 0 && a > max_int / b then failwith "product exceeds benchmark integer representation";
  a * b

let power base exponent =
  let rec loop acc n =
    if n = 0 then acc
    else if base <> 0 && acc > max_int / base then failwith "power exceeds benchmark integer representation"
    else loop (acc * base) (n - 1)
  in loop 1 exponent
