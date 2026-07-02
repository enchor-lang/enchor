open Runtime
open Effect
open Effect.Deep

let test () = 
  let _ = Printf.printf "Hello from P!\n" in
  let _ = Printf.printf "Hello from Q!\n" in
  ()

[%%choreff
[@@@effects_check]

type _ Effect.t += Yield: (int [@at P]) -> (unit [@at P]) t [@procs (P)]
  | Exception: (string [@at P]) -> (unit [@at P]) t [@procs (P)]

type[@procs P] chor_list =
  | Nil
  | Cons of (int [@at P]) * (chor_list [@procs P])


let stream_for_each(P, Q) 
    (producer: (unit [@at P]) -> (unit [@at P]) [@effects [Yield(P)]]) 
    (on_value: (int [@at P]) -> (unit [@at P]) [@via [Q]])
    : unit [@at P] =
  match producer (() [@at P]) with
    | _ -> select (P,Q) "stop"; () [@at P]
    | effect (Yield value), cont [@procs P] ->
        select (P, Q) "value";
        let _ = on_value value in
        cont (() [@at P])

let [@effects (Yield(A))] rec producer(A) (ni: (int [@at A]) * (int [@at A])) (_: unit [@at A]): unit [@at A] =
  let (n, i) = ni in
  if [%at A (i < n)] then
    let _ = [%at A (Printf.printf "Producing: %d\n" i)] in
    let _ = perform ((Yield(A)) i) in
    producer A (n, [%at A (i + 1)]) (() [@at A])
  else
    () [@at A]

let [@effects [Yield(A); Exception(A)]] rec producer_iterator(A) 
  (f: (int [@at A]) -> (unit [@at A]) [@effects [Yield(A)]]) (i: int [@at A]) (n: int [@at A]): unit [@at A] =
  if [%at A (i < n)] then
    let _ = [%at A (Printf.printf "Producing: %d\n" i)] in
    let _ = f(i) in
    producer_iterator A f [%at A (i + 1)] n
  else
    perform ((Exception(A)) [%at A (Printf.sprintf "Finished producing up to %d" n)])

let consumer(P, C): unit [@at C] = 
    match producer_iterator(P) (fun (x: int [@at P]) -> perform ((Yield(P)) x)) (0 [@at P]) (10 [@at P]) with
    | _ -> select (P, C) "stop"; () [@at C]
    | effect (Yield value), _cont [@procs P] ->
        select (P, C) "value";
        let value_C = com(P, C) value in
        let _ = [%at C (Printf.printf "Consumed: %d\n" value_C)] in
        _cont (() [@at P])
    | effect (Exception msg), _cont [@procs P] ->
        select (P, C) "exception";
        let msg_C = com(P, C) msg in
        let _ = [%at C (Printf.printf "Exception: %s\n" msg_C)] in
        () [@at C]



let rec create_list A (i: int [@at A]) (n: int [@at A]): (chor_list [@procs A]) =
  if [%at A (i > n)] then
    Nil(A)
  else
    let tail = create_list A [%at A (i + 1)] n in
    (Cons(A)) (i, tail)

let [@effects Yield(A)] rec list_producer(A) (lst: chor_list [@procs A]) (_: unit [@at A]): unit [@at A] =
  match lst with
  | Nil -> () [@at A]
  | Cons (i, tail) ->
      let _ = [%at A (Printf.printf "Producing from list: %d\n" i)] in
      let _ = perform ((Yield(A)) i) in
      list_producer A tail (() [@at A])
  
let stream_map(A, B) (stream: ((int [@at A]) -> (unit [@at A]) [@via [B]]) -> (unit [@at A])) 
    (f: (int [@at A]) -> (int [@at A]))
    (on_value: (int [@at A]) -> (unit [@at A]) [@via [B]]): (unit [@at A]) =
  stream (fun (v: int [@at A]) -> on_value (f v))
  
let stream_com(A, B) (stream: ((int [@at A]) -> (unit [@at A]) [@via [B]]) -> (unit [@at A]))
    (on_value: (int [@at B]) -> (unit [@at B]) [@via [A]]): (unit [@at B]) =
  let _ = stream (fun (v: int [@at A]) -> let _ = on_value (com (A, B) v) in () [@at A]) in
  () [@at B]


let main(P, Q): unit [@at Q] =
    let stream_at_P = stream_for_each(P, Q) (list_producer(P) (create_list(P) (0 [@at P]) (10 [@at P]))) in
    let stream_at_Q = stream_com(P, Q) stream_at_P in
    let stream_mapped = stream_map(Q, P) stream_at_Q (fun (x: int [@at Q]) -> [%at Q (x * 2 + 1)]) in
      stream_mapped (fun (x: int [@at Q]) -> [%at Q (Printf.printf "Q: %d\n" x)]) 

]

let () =
  Runtime.setup [ "P"; "Q" ];
  Runtime.run "P" (fun () -> ignore (consumer_0 "Q"));
  Runtime.run "Q" (fun () -> ignore (consumer_1 "P"));
  Runtime.wait_all ()