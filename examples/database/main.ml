open Runtime
open Effect
open Effect.Deep

let db : (string, int) Hashtbl.t = Hashtbl.create 16

let update (data : int) : int = data + 1
let lookup (key : string) : int = Option.value ~default:0 (Hashtbl.find_opt db key)
let store (key : string) (v : int) : unit = Hashtbl.replace db key v

[%%choreff

type _ Effect.t += 
    | Get: (string [@at C]) -> (int [@at C]) t [@procs C]
    | Set: (string [@at C]) * (int [@at C]) -> (unit [@at C]) t [@procs C]

let [@effects [Get(C); Set(C)]] update_data(C) (user_id: string [@at C]): unit [@at C] =
  let data = perform ((Get(C)) user_id) in
  let new_data = [%at C (update data)] in
  perform ((Set(C)) (user_id, new_data))

let database_handler(DB, C) (user_id: string [@at DB]): unit [@at DB] =
    let user_id_C = com (DB, C) user_id in
    match update_data(C) user_id_C with
    | effect (Get uid), cont [@procs C] ->
        select (C, DB) "get";
        let id_DB = com(C, DB) uid in
        let data_DB = [%at DB (lookup id_DB)] in
        cont (com(DB, C) data_DB)
    | effect (Set (uid, data)), cont [@procs C] ->
        select (C, DB) "set";
        let id_DB = com(C, DB) uid in
        let data_DB = com(C, DB) data in
        [%at DB (store id_DB data_DB)];
        cont (() [@at C])
    | _ -> select (C, DB) "done"; () [@at DB]

let update_data(C, DB) (user_id: string [@at C]) 
        (get: (string [@at C]) -> (int [@at C]) [@via [DB]])
        (set: (string [@at C]) -> ((int [@at C]) -> (unit [@at C]) [@via [DB]])): unit [@at C] =
    let data = get user_id in
    let new_data = [%at C (update data)] in
    set user_id new_data

let database_handler(DB, C) (user_id: string [@at DB]): unit [@at C] =
    let get = (fun (user_id: string [@at C]) ->
        select (C, DB) "get";
        let id_DB = com(C, DB) user_id in
        let data_DB = [%at DB (lookup id_DB)] in
        com(DB, C) data_DB) in
    let set = (fun (user_id: string [@at C]) (data: int [@at C]) ->
        select (C, DB) "set";
        let id_DB = com(C, DB) user_id in
        let data_DB = com(C, DB) data in
        [%at DB (store id_DB data_DB)];
        (() [@at C])) in
    update_data(C, DB) (com (DB, C) user_id) get set
        
]

let () =
  Runtime.setup [ "DB"; "C" ];
  Runtime.run "DB" (fun () -> ignore (database_handler_0 "C" "user123"));
  Runtime.run "C" (fun () -> ignore (database_handler_1 "DB"));
  Runtime.wait_all ()
