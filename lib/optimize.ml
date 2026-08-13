module IntMap = Map.Make (Int)
module IntSet = Set.Make (Int)
module StringMap = Map.Make (String)
module StringSet = Set.Make (String)

type value =
  | Const of int
  | Copy of int

type expr_key =
  | EUnary of Ast.unop * Ir.operand
  | EBinary of Ast.binop * Ir.operand * Ir.operand
  | EShiftLeft of Ir.operand * int

module ExprMap = Map.Make (struct
  type t = expr_key

  let compare = compare
end)

let i32 value =
  Int32.to_int (Int32.of_int value)

let apply_unop op value =
  match op with
  | Ast.Pos -> i32 value
  | Ast.Neg -> Int32.(to_int (neg (of_int value)))
  | Ast.LNot -> if value = 0 then 1 else 0

let apply_binop op lhs rhs =
  match op with
  | Ast.Add -> Some Int32.(to_int (add (of_int lhs) (of_int rhs)))
  | Ast.Sub -> Some Int32.(to_int (sub (of_int lhs) (of_int rhs)))
  | Ast.Mul -> Some Int32.(to_int (mul (of_int lhs) (of_int rhs)))
  | Ast.Div ->
      if rhs = 0 then None
      else Some Int32.(to_int (div (of_int lhs) (of_int rhs)))
  | Ast.Mod ->
      if rhs = 0 then None
      else Some Int32.(to_int (rem (of_int lhs) (of_int rhs)))
  | Ast.Lt -> Some (if lhs < rhs then 1 else 0)
  | Ast.Gt -> Some (if lhs > rhs then 1 else 0)
  | Ast.Le -> Some (if lhs <= rhs then 1 else 0)
  | Ast.Ge -> Some (if lhs >= rhs then 1 else 0)
  | Ast.Eq -> Some (if lhs = rhs then 1 else 0)
  | Ast.Ne -> Some (if lhs <> rhs then 1 else 0)
  | Ast.LAnd -> Some (if lhs <> 0 && rhs <> 0 then 1 else 0)
  | Ast.LOr -> Some (if lhs <> 0 || rhs <> 0 then 1 else 0)

let rec value_depends_on env seen target = function
  | Const _ -> false
  | Copy reg ->
      reg = target
      ||
      if IntSet.mem reg seen then false
      else
        match IntMap.find_opt reg env with
        | None -> false
        | Some value -> value_depends_on env (IntSet.add reg seen) target value

let kill_reg reg env =
  env
  |> IntMap.remove reg
  |> IntMap.filter (fun _ value -> not (value_depends_on env IntSet.empty reg value))

let define_value dest value env =
  IntMap.add dest value (kill_reg dest env)

let rec rewrite_reg env seen reg =
  if IntSet.mem reg seen then Ir.Reg reg
  else
    match IntMap.find_opt reg env with
    | Some (Const value) -> Ir.Imm value
    | Some (Copy source) -> (
        match rewrite_reg env (IntSet.add reg seen) source with
        | Ir.Imm _ as imm -> imm
        | Ir.Reg resolved -> Ir.Reg resolved)
    | None -> Ir.Reg reg

let rewrite_operand env = function
  | Ir.Imm _ as imm -> imm
  | Ir.Reg reg -> rewrite_reg env IntSet.empty reg

let clear_dest env = function
  | None -> env
  | Some reg -> kill_reg reg env

let same_operand lhs rhs =
  match (lhs, rhs) with
  | Ir.Imm lhs, Ir.Imm rhs -> lhs = rhs
  | Ir.Reg lhs, Ir.Reg rhs -> lhs = rhs
  | _ -> false

let commutative_binop = function
  | Ast.Add | Ast.Mul | Ast.Eq | Ast.Ne | Ast.LAnd | Ast.LOr -> true
  | Ast.Sub | Ast.Div | Ast.Mod | Ast.Lt | Ast.Gt | Ast.Le | Ast.Ge -> false

let canonical_binop op lhs rhs =
  if commutative_binop op && compare rhs lhs < 0 then (rhs, lhs) else (lhs, rhs)

let operand_regs = function
  | Ir.Imm _ -> IntSet.empty
  | Ir.Reg reg -> IntSet.singleton reg

let expr_regs = function
  | EUnary (_, operand) | EShiftLeft (operand, _) -> operand_regs operand
  | EBinary (_, lhs, rhs) -> IntSet.union (operand_regs lhs) (operand_regs rhs)

let expr_depends_on reg expr =
  IntSet.mem reg (expr_regs expr)

let kill_exprs reg exprs =
  ExprMap.filter
    (fun expr source -> source <> reg && not (expr_depends_on reg expr))
    exprs

let is_power_of_two value =
  value > 0 && value land (value - 1) = 0

let log2 value =
  let rec loop shift value =
    if value = 1 then shift else loop (shift + 1) (value lsr 1)
  in
  loop 0 value

let move_or_nop dest operand =
  match operand with
  | Ir.Reg reg when reg = dest -> []
  | _ -> [ Ir.Move (dest, operand) ]

let unary_instr dest op operand =
  match operand with
  | Ir.Imm value -> [ Ir.Move (dest, Ir.Imm (apply_unop op value)) ]
  | Ir.Reg _ -> [ Ir.Unary (dest, op, operand) ]

let expr_of_instr = function
  | Ir.Unary (_, op, operand) -> Some (EUnary (op, operand))
  | Ir.Binary (_, op, lhs, rhs) ->
      let lhs, rhs = canonical_binop op lhs rhs in
      Some (EBinary (op, lhs, rhs))
  | Ir.ShiftLeft (_, operand, amount) -> Some (EShiftLeft (operand, amount))
  | _ -> None

let expr_of_instrs = function
  | [ instr ] -> expr_of_instr instr
  | _ -> None

let simplified_binary dest op lhs rhs =
  match (lhs, rhs) with
  | Ir.Imm lhs_value, Ir.Imm rhs_value -> (
      match apply_binop op lhs_value rhs_value with
      | Some value -> [ Ir.Move (dest, Ir.Imm value) ]
      | None -> [ Ir.Binary (dest, op, lhs, rhs) ])
  | _ -> (
      match (op, lhs, rhs) with
      | Ast.Add, operand, Ir.Imm 0 | Ast.Add, Ir.Imm 0, operand ->
          move_or_nop dest operand
      | Ast.Sub, operand, Ir.Imm 0 -> move_or_nop dest operand
      | Ast.Sub, Ir.Imm 0, operand -> unary_instr dest Ast.Neg operand
      | Ast.Mul, _, Ir.Imm 0 | Ast.Mul, Ir.Imm 0, _ ->
          [ Ir.Move (dest, Ir.Imm 0) ]
      | Ast.Mul, operand, Ir.Imm 1 | Ast.Mul, Ir.Imm 1, operand ->
          move_or_nop dest operand
      | Ast.Mul, operand, Ir.Imm (-1) | Ast.Mul, Ir.Imm (-1), operand ->
          unary_instr dest Ast.Neg operand
      | Ast.Add, lhs, rhs when same_operand lhs rhs ->
          [ Ir.ShiftLeft (dest, lhs, 1) ]
      | Ast.Mul, operand, Ir.Imm value
        when is_power_of_two value && log2 value < 32 ->
          [ Ir.ShiftLeft (dest, operand, log2 value) ]
      | Ast.Mul, Ir.Imm value, operand
        when is_power_of_two value && log2 value < 32 ->
          [ Ir.ShiftLeft (dest, operand, log2 value) ]
      | Ast.Div, operand, Ir.Imm 1 -> move_or_nop dest operand
      | Ast.Div, operand, Ir.Imm (-1) -> unary_instr dest Ast.Neg operand
      | Ast.Div, Ir.Imm 0, _ -> [ Ir.Move (dest, Ir.Imm 0) ]
      | Ast.Mod, _, Ir.Imm 1 | Ast.Mod, _, Ir.Imm (-1) | Ast.Mod, Ir.Imm 0, _
        ->
          [ Ir.Move (dest, Ir.Imm 0) ]
      | (Ast.Eq | Ast.Le | Ast.Ge), _, _ when same_operand lhs rhs ->
          [ Ir.Move (dest, Ir.Imm 1) ]
      | (Ast.Ne | Ast.Lt | Ast.Gt), _, _ when same_operand lhs rhs ->
          [ Ir.Move (dest, Ir.Imm 0) ]
      | Ast.LAnd, _, Ir.Imm 0 | Ast.LAnd, Ir.Imm 0, _ ->
          [ Ir.Move (dest, Ir.Imm 0) ]
      | Ast.LOr, _, Ir.Imm value when value <> 0 ->
          [ Ir.Move (dest, Ir.Imm 1) ]
      | Ast.LOr, Ir.Imm value, _ when value <> 0 ->
          [ Ir.Move (dest, Ir.Imm 1) ]
      | _ -> [ Ir.Binary (dest, op, lhs, rhs) ])

let value_from_instr dest = function
  | [ Ir.Move (_, Ir.Imm value) ] -> Some (Const value)
  | [ Ir.Move (_, Ir.Reg reg) ] when reg <> dest -> Some (Copy reg)
  | [] -> None
  | _ -> None

let apply_cse dest instrs exprs =
  match expr_of_instrs instrs with
  | None -> instrs
  | Some expr -> (
      match ExprMap.find_opt expr exprs with
      | Some source -> move_or_nop dest (Ir.Reg source)
      | None -> instrs)

let remember_expr dest instrs exprs =
  let exprs = kill_exprs dest exprs in
  match expr_of_instrs instrs with
  | Some expr when not (expr_depends_on dest expr) -> ExprMap.add expr dest exprs
  | _ -> exprs

let add_rewritten instrs acc =
  List.rev_append instrs acc

let optimize_instrs body =
  let rec loop env exprs reachable acc = function
    | [] -> List.rev acc
    | Ir.Label label :: rest ->
        loop IntMap.empty ExprMap.empty true (Ir.Label label :: acc) rest
    | _ :: rest when not reachable -> loop env exprs false acc rest
    | instr :: rest -> (
        match instr with
        | Ir.LoadParam (dest, index) ->
            loop (kill_reg dest env) (kill_exprs dest exprs) true
              (Ir.LoadParam (dest, index) :: acc)
              rest
        | Ir.Move (dest, operand) ->
            let operand = rewrite_operand env operand in
            let instrs = move_or_nop dest operand in
            let env =
              match operand with
              | Ir.Reg reg when reg = dest -> env
              | Ir.Imm value -> define_value dest (Const value) env
              | Ir.Reg reg -> define_value dest (Copy reg) env
            in
            let exprs = kill_exprs dest exprs in
            loop env exprs true (add_rewritten instrs acc) rest
        | Ir.Unary (dest, op, operand) ->
            let operand = rewrite_operand env operand in
            let instrs = unary_instr dest op operand |> fun instrs -> apply_cse dest instrs exprs in
            let env =
              match value_from_instr dest instrs with
              | Some value -> define_value dest value env
              | None -> kill_reg dest env
            in
            let exprs = remember_expr dest instrs exprs in
            loop env exprs true (add_rewritten instrs acc) rest
        | Ir.Binary (dest, op, lhs, rhs) ->
            let lhs = rewrite_operand env lhs in
            let rhs = rewrite_operand env rhs in
            let instrs = simplified_binary dest op lhs rhs |> fun instrs -> apply_cse dest instrs exprs in
            let env =
              match value_from_instr dest instrs with
              | Some value -> define_value dest value env
              | None -> kill_reg dest env
            in
            let exprs = remember_expr dest instrs exprs in
            loop env exprs true (add_rewritten instrs acc) rest
        | Ir.ShiftLeft (dest, operand, amount) ->
            let operand = rewrite_operand env operand in
            let instrs =
              match operand with
              | Ir.Imm value ->
                  [ Ir.Move
                      ( dest,
                        Ir.Imm
                          Int32.(
                            to_int
                              (shift_left (of_int value) amount)) ) ]
              | Ir.Reg _ when amount = 0 -> move_or_nop dest operand
              | Ir.Reg _ -> [ Ir.ShiftLeft (dest, operand, amount) ]
            in
            let instrs = apply_cse dest instrs exprs in
            let env =
              match value_from_instr dest instrs with
              | Some value -> define_value dest value env
              | None -> kill_reg dest env
            in
            let exprs = remember_expr dest instrs exprs in
            loop env exprs true (add_rewritten instrs acc) rest
        | Ir.LoadGlobal (dest, name) ->
            loop (kill_reg dest env) (kill_exprs dest exprs) true
              (Ir.LoadGlobal (dest, name) :: acc)
              rest
        | Ir.Label label ->
            loop IntMap.empty ExprMap.empty true (Ir.Label label :: acc) rest
        | Ir.StoreGlobal (name, operand) ->
            let operand = rewrite_operand env operand in
            loop env exprs true (Ir.StoreGlobal (name, operand) :: acc) rest
        | Ir.Call (dest, name, args) ->
            let args = List.map (rewrite_operand env) args in
            let env = clear_dest env dest in
            let exprs =
              match dest with
              | None -> exprs
              | Some reg -> kill_exprs reg exprs
            in
            loop env exprs true (Ir.Call (dest, name, args) :: acc) rest
        | Ir.BranchZero (operand, label) ->
            let operand = rewrite_operand env operand in
            let acc, env, exprs, reachable =
              match operand with
              | Ir.Imm 0 -> (Ir.Jump label :: acc, IntMap.empty, ExprMap.empty, false)
              | Ir.Imm _ -> (acc, env, exprs, true)
              | _ ->
                  ( Ir.BranchZero (operand, label) :: acc,
                    IntMap.empty,
                    ExprMap.empty,
                    true )
            in
            loop env exprs reachable acc rest
        | Ir.Jump label ->
            loop IntMap.empty ExprMap.empty false (Ir.Jump label :: acc) rest
        | Ir.Return operand ->
            let operand = rewrite_operand env operand in
            loop IntMap.empty ExprMap.empty false (Ir.Return operand :: acc) rest)
  in
  body |> loop IntMap.empty ExprMap.empty true []

let remove_redundant_jumps body =
  let rec remove_redundant_jumps acc = function
    | Ir.Jump target :: Ir.Label label :: rest when target = label ->
        remove_redundant_jumps (Ir.Label label :: acc) rest
    | instr :: rest -> remove_redundant_jumps (instr :: acc) rest
    | [] -> List.rev acc
  in
  remove_redundant_jumps [] body

let reachable_indices body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let seen = Array.make count false in
  let rec visit = function
    | [] -> ()
    | index :: rest ->
        if index < 0 || index >= count || seen.(index) then visit rest
        else (
          seen.(index) <- true;
          visit (cfg.Cfg.succs.(index) @ rest))
  in
  if count > 0 then visit [ 0 ];
  seen

let remove_unreachable_instrs body =
  let reachable = reachable_indices body in
  body
  |> List.mapi (fun index instr -> (index, instr))
  |> List.filter_map (fun (index, instr) ->
         if reachable.(index) then Some instr else None)

let referenced_labels body =
  List.fold_left
    (fun labels instr ->
      match instr with
      | Ir.BranchZero (_, label) | Ir.Jump label -> StringSet.add label labels
      | _ -> labels)
    StringSet.empty body

let remove_unused_labels body =
  let labels = referenced_labels body in
  List.filter
    (function
      | Ir.Label label -> StringSet.mem label labels
      | _ -> true)
    body

let removable_dead_def instr live_out =
  let dead reg = not (Liveness.IntSet.mem reg live_out) in
  match instr with
  | Ir.LoadParam (dest, _) when dead dest -> true
  | Ir.Move (dest, _) when dead dest -> true
  | Ir.Unary (dest, _, _) when dead dest -> true
  | Ir.Binary (dest, _, _, _) when dead dest -> true
  | Ir.ShiftLeft (dest, _, _) when dead dest -> true
  | Ir.LoadGlobal (dest, _) when dead dest -> true
  | _ -> false

let eliminate_dead_defs body =
  let rec fix body =
    let cfg = Cfg.of_instrs body in
    let liveness = Liveness.analyze cfg in
    let filtered =
      cfg.instrs
      |> Array.to_list
      |> List.mapi (fun index instr -> (index, instr))
      |> List.filter_map (fun (index, instr) ->
             if removable_dead_def instr liveness.live_out.(index) then None
             else Some instr)
    in
    if List.length filtered = List.length body then body else fix filtered
  in
  fix body

let resets_dead_store_block = function
  | Ir.Label _ | Ir.BranchZero _ | Ir.Jump _ | Ir.Return _ | Ir.Call _ -> true
  | _ -> false

let eliminate_dead_stores body =
  let optimize_block block =
    let _, kept =
      block
      |> List.rev
      |> List.fold_left
        (fun (overwritten, kept) instr ->
          match instr with
          | Ir.StoreGlobal (name, _) ->
              if StringSet.mem name overwritten then (overwritten, kept)
              else (StringSet.add name overwritten, instr :: kept)
          | Ir.LoadGlobal (_, name) ->
              (StringSet.remove name overwritten, instr :: kept)
          | _ -> (overwritten, instr :: kept))
        (StringSet.empty, [])
    in
    kept
  in
  let flush acc_rev block_rev boundary =
    let optimized = block_rev |> List.rev |> optimize_block in
    match boundary with
    | None -> List.rev (List.rev_append optimized acc_rev)
    | Some instr -> instr :: List.rev_append optimized acc_rev
  in
  let rec loop acc_rev block_rev = function
    | [] -> flush acc_rev block_rev None
    | instr :: rest when resets_dead_store_block instr ->
        loop (flush acc_rev block_rev (Some instr)) [] rest
    | instr :: rest -> loop acc_rev (instr :: block_rev) rest
  in
  loop [] [] body

type lattice =
  | LUnknown
  | LConst of int
  | LOverdef

let lattice_equal lhs rhs =
  match (lhs, rhs) with
  | LUnknown, LUnknown | LOverdef, LOverdef -> true
  | LConst lhs, LConst rhs -> lhs = rhs
  | _ -> false

let merge_lattice lhs rhs =
  match (lhs, rhs) with
  | LUnknown, value | value, LUnknown -> value
  | LConst lhs, LConst rhs when lhs = rhs -> LConst lhs
  | _ -> LOverdef

let get_lattice reg env =
  IntMap.find_opt reg env |> Option.value ~default:LUnknown

let set_lattice reg value env =
  IntMap.add reg value env

let merge_env lhs rhs =
  IntMap.merge
    (fun _ lhs rhs ->
      match (lhs, rhs) with
      | None, None -> None
      | Some value, None | None, Some value -> Some value
      | Some lhs, Some rhs -> Some (merge_lattice lhs rhs))
    lhs rhs

let env_equal lhs rhs =
  IntMap.equal lattice_equal lhs rhs

let const_operand env = function
  | Ir.Imm value -> LConst value
  | Ir.Reg reg -> get_lattice reg env

let rewrite_const_operand env = function
  | Ir.Imm _ as imm -> imm
  | Ir.Reg reg -> (
      match get_lattice reg env with
      | LConst value -> Ir.Imm value
      | LUnknown | LOverdef -> Ir.Reg reg)

let const_unop op operand =
  match operand with
  | LConst value -> LConst (apply_unop op value)
  | LUnknown -> LUnknown
  | LOverdef -> LOverdef

let const_binop op lhs rhs =
  match (lhs, rhs) with
  | LConst lhs, LConst rhs -> (
      match apply_binop op lhs rhs with
      | Some value -> LConst value
      | None -> LOverdef)
  | LOverdef, _ | _, LOverdef -> LOverdef
  | LUnknown, _ | _, LUnknown -> LUnknown

let define_const dest value env =
  set_lattice dest value env

let transfer_const env instr =
  match instr with
  | Ir.LoadParam (dest, _) | Ir.LoadGlobal (dest, _) ->
      define_const dest LOverdef env
  | Ir.Move (dest, operand) ->
      define_const dest (const_operand env operand) env
  | Ir.Unary (dest, op, operand) ->
      define_const dest (const_unop op (const_operand env operand)) env
  | Ir.Binary (dest, op, lhs, rhs) ->
      define_const dest
        (const_binop op (const_operand env lhs) (const_operand env rhs))
        env
  | Ir.ShiftLeft (dest, operand, amount) -> (
      match const_operand env operand with
      | LConst value ->
          define_const dest
            (LConst Int32.(to_int (shift_left (of_int value) amount)))
            env
      | LUnknown -> define_const dest LUnknown env
      | LOverdef -> define_const dest LOverdef env)
  | Ir.Call (dest, _, _) -> (
      match dest with
      | None -> env
      | Some dest -> define_const dest LOverdef env)
  | Ir.Label _ | Ir.StoreGlobal _ | Ir.BranchZero _ | Ir.Jump _ | Ir.Return _ ->
      env

let effective_succs env cfg index =
  match cfg.Cfg.instrs.(index) with
  | Ir.BranchZero (operand, _) -> (
      match rewrite_const_operand env operand with
      | Ir.Imm 0 -> [ List.hd cfg.Cfg.succs.(index) ]
      | Ir.Imm _ -> (
          match cfg.Cfg.succs.(index) with
          | _target :: fallthrough :: _ -> [ fallthrough ]
          | [] | [ _ ] -> [])
      | Ir.Reg _ -> cfg.Cfg.succs.(index))
  | _ -> cfg.Cfg.succs.(index)

let constant_dataflow body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let in_envs = Array.make count IntMap.empty in
  let out_envs = Array.make count IntMap.empty in
  let reachable = Array.make count false in
  let changed = ref true in
  if count > 0 then reachable.(0) <- true;
  while !changed do
    changed := false;
    for index = 0 to count - 1 do
      if reachable.(index) then (
        let in_env =
          List.fold_left
            (fun env pred ->
              if reachable.(pred) then merge_env env out_envs.(pred) else env)
            IntMap.empty cfg.Cfg.preds.(index)
        in
        if not (env_equal in_env in_envs.(index)) then (
          in_envs.(index) <- in_env;
          changed := true);
        let out_env = transfer_const in_env cfg.Cfg.instrs.(index) in
        if not (env_equal out_env out_envs.(index)) then (
          out_envs.(index) <- out_env;
          changed := true);
        List.iter
          (fun succ ->
            if not reachable.(succ) then (
              reachable.(succ) <- true;
              changed := true))
          (effective_succs out_env cfg index))
    done
  done;
  (cfg, in_envs, out_envs, reachable)

let rewrite_with_constants body =
  let cfg, in_envs, out_envs, reachable = constant_dataflow body in
  let label_map =
    Array.fold_left
      (fun (index, labels) instr ->
        match instr with
        | Ir.Label label -> (index + 1, StringMap.add label index labels)
        | _ -> (index + 1, labels))
      (0, StringMap.empty) cfg.Cfg.instrs
    |> snd
  in
  cfg.Cfg.instrs
  |> Array.to_list
  |> List.mapi (fun index instr -> (index, instr))
  |> List.filter_map (fun (index, instr) ->
         if not reachable.(index) then None
         else
           let env = in_envs.(index) in
           let out_env = out_envs.(index) in
           match instr with
           | Ir.Move (dest, operand) ->
               Some (Ir.Move (dest, rewrite_const_operand env operand))
           | Ir.Unary (dest, op, operand) -> (
               let operand = rewrite_const_operand env operand in
               match const_unop op (const_operand env operand) with
               | LConst value -> Some (Ir.Move (dest, Ir.Imm value))
               | LUnknown | LOverdef -> Some (Ir.Unary (dest, op, operand)))
           | Ir.Binary (dest, op, lhs, rhs) -> (
               let lhs = rewrite_const_operand env lhs in
               let rhs = rewrite_const_operand env rhs in
               match const_binop op (const_operand env lhs) (const_operand env rhs) with
               | LConst value -> Some (Ir.Move (dest, Ir.Imm value))
               | LUnknown | LOverdef -> Some (Ir.Binary (dest, op, lhs, rhs)))
           | Ir.ShiftLeft (dest, operand, amount) -> (
               let operand = rewrite_const_operand env operand in
               match operand with
               | Ir.Imm value ->
                   Some
                     (Ir.Move
                        ( dest,
                          Ir.Imm Int32.(to_int (shift_left (of_int value) amount)) ))
               | Ir.Reg _ -> Some (Ir.ShiftLeft (dest, operand, amount)))
           | Ir.StoreGlobal (name, operand) ->
               Some (Ir.StoreGlobal (name, rewrite_const_operand env operand))
           | Ir.Call (dest, name, args) ->
               Some (Ir.Call (dest, name, List.map (rewrite_const_operand env) args))
           | Ir.BranchZero (operand, label) -> (
               match rewrite_const_operand env operand with
               | Ir.Imm 0 -> Some (Ir.Jump label)
               | Ir.Imm _ -> None
               | operand -> Some (Ir.BranchZero (operand, label)))
           | Ir.Return operand ->
               Some (Ir.Return (rewrite_const_operand env operand))
           | Ir.Jump label -> (
               match StringMap.find_opt label label_map with
               | Some target when not reachable.(target) -> None
               | _ -> Some instr)
           | Ir.LoadParam (dest, index) -> (
               match get_lattice dest out_env with
               | LConst value -> Some (Ir.Move (dest, Ir.Imm value))
               | LUnknown | LOverdef -> Some (Ir.LoadParam (dest, index)))
           | Ir.LoadGlobal _ | Ir.Label _ -> Some instr)

let intersect_exprs lhs rhs =
  ExprMap.merge
    (fun _ lhs rhs ->
      match (lhs, rhs) with
      | Some lhs, Some rhs when lhs = rhs -> Some lhs
      | _ -> None)
    lhs rhs

let exprs_equal lhs rhs =
  ExprMap.equal Int.equal lhs rhs

let instr_dest = function
  | Ir.LoadParam (dest, _) | Ir.Move (dest, _) | Ir.Unary (dest, _, _)
  | Ir.Binary (dest, _, _, _) | Ir.ShiftLeft (dest, _, _)
  | Ir.LoadGlobal (dest, _) ->
      Some dest
  | Ir.Call (dest, _, _) -> dest
  | Ir.Label _ | Ir.StoreGlobal _ | Ir.BranchZero _ | Ir.Jump _ | Ir.Return _ ->
      None

let transfer_exprs exprs instr =
  let exprs =
    match instr_dest instr with
    | None -> exprs
    | Some dest -> kill_exprs dest exprs
  in
  match expr_of_instr instr with
  | Some expr -> (
      match instr_dest instr with
      | Some dest when not (expr_depends_on dest expr) -> ExprMap.add expr dest exprs
      | _ -> exprs)
  | None -> exprs

let global_cse body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let in_exprs = Array.make count ExprMap.empty in
  let out_exprs = Array.make count ExprMap.empty in
  let reachable = reachable_indices body in
  let changed = ref true in
  while !changed do
    changed := false;
    for index = 0 to count - 1 do
      if reachable.(index) then (
        let pred_exprs =
          cfg.Cfg.preds.(index)
          |> List.filter (fun pred -> reachable.(pred))
          |> List.map (fun pred -> out_exprs.(pred))
        in
        let in_expr =
          match pred_exprs with
          | [] -> ExprMap.empty
          | first :: rest -> List.fold_left intersect_exprs first rest
        in
        if not (exprs_equal in_expr in_exprs.(index)) then (
          in_exprs.(index) <- in_expr;
          changed := true);
        let out_expr = transfer_exprs in_expr cfg.Cfg.instrs.(index) in
        if not (exprs_equal out_expr out_exprs.(index)) then (
          out_exprs.(index) <- out_expr;
          changed := true))
    done
  done;
  cfg.Cfg.instrs
  |> Array.to_list
  |> List.mapi (fun index instr -> (index, instr))
  |> List.filter_map (fun (index, instr) ->
         if not reachable.(index) then None
         else
           match expr_of_instr instr with
           | Some expr -> (
               match (instr_dest instr, ExprMap.find_opt expr in_exprs.(index)) with
               | Some dest, Some source when source <> dest ->
                   Some (Ir.Move (dest, Ir.Reg source))
               | _ -> Some instr)
           | None -> Some instr)

let set_of_list values =
  List.fold_left (fun set value -> IntSet.add value set) IntSet.empty values

let all_indices count =
  List.init count (fun index -> index) |> set_of_list

let intersect_sets = function
  | [] -> IntSet.empty
  | first :: rest -> List.fold_left IntSet.inter first rest

let dominators cfg =
  let count = Array.length cfg.Cfg.instrs in
  let doms = Array.make count IntSet.empty in
  if count > 0 then (
    let all = all_indices count in
    for index = 0 to count - 1 do
      doms.(index) <- if index = 0 then IntSet.singleton 0 else all
    done;
    let changed = ref true in
    while !changed do
      changed := false;
      for index = 1 to count - 1 do
        let pred_doms = List.map (fun pred -> doms.(pred)) cfg.Cfg.preds.(index) in
        let next = IntSet.add index (intersect_sets pred_doms) in
        if not (IntSet.equal next doms.(index)) then (
          doms.(index) <- next;
          changed := true)
      done
    done);
  doms

let dominates doms dominator node =
  IntSet.mem dominator doms.(node)

let natural_loop cfg header latch =
  let rec visit seen = function
    | [] -> seen
    | node :: rest ->
        if IntSet.mem node seen then visit seen rest
        else visit (IntSet.add node seen) (cfg.Cfg.preds.(node) @ rest)
  in
  visit (IntSet.singleton header) [ latch ]

let loop_defs cfg nodes =
  IntSet.fold
    (fun node defs -> IntSet.union defs cfg.Cfg.defs.(node))
    nodes IntSet.empty

let pure_hoistable_instr = function
  | Ir.Move _ | Ir.Unary _ | Ir.ShiftLeft _ -> true
  | Ir.Binary (_, (Ast.Div | Ast.Mod), _, _) -> false
  | Ir.Binary _ -> true
  | Ir.LoadParam _ | Ir.LoadGlobal _ | Ir.StoreGlobal _ | Ir.Call _ | Ir.Label _
  | Ir.BranchZero _ | Ir.Jump _ | Ir.Return _ ->
      false

let loop_global_effects cfg nodes =
  IntSet.fold
    (fun node (written, has_call) ->
      match cfg.Cfg.instrs.(node) with
      | Ir.StoreGlobal (name, _) -> (StringSet.add name written, has_call)
      | Ir.Call _ -> (written, true)
      | _ -> (written, has_call))
    nodes (StringSet.empty, false)

let instr_operands = function
  | Ir.Move (_, operand) | Ir.Unary (_, _, operand)
  | Ir.ShiftLeft (_, operand, _) ->
      [ operand ]
  | Ir.Binary (_, _, lhs, rhs) -> [ lhs; rhs ]
  | Ir.Call (_, _, args) -> args
  | Ir.StoreGlobal (_, operand) | Ir.BranchZero (operand, _) | Ir.Return operand ->
      [ operand ]
  | Ir.LoadParam _ | Ir.LoadGlobal _ | Ir.Label _ | Ir.Jump _ -> []

let operand_invariant defs invariant_defs = function
  | Ir.Imm _ -> true
  | Ir.Reg reg -> (not (IntSet.mem reg defs)) || IntSet.mem reg invariant_defs

let definition_counts body =
  List.fold_left
    (fun counts instr ->
      match instr_dest instr with
      | None -> counts
      | Some dest ->
          let count = IntMap.find_opt dest counts |> Option.value ~default:0 in
          IntMap.add dest (count + 1) counts)
    IntMap.empty body

let single_definition counts reg =
  IntMap.find_opt reg counts |> Option.value ~default:0 = 1

let licm_once body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let doms = dominators cfg in
  let def_counts = definition_counts body in
  let backedges =
    List.init count (fun index ->
        cfg.Cfg.succs.(index)
        |> List.filter_map (fun succ ->
               if dominates doms succ index then Some (succ, index) else None))
    |> List.concat
  in
  let try_loop (header, latch) =
    let nodes = natural_loop cfg header latch in
    let defs = loop_defs cfg nodes in
    let written_globals, loop_has_call = loop_global_effects cfg nodes in
    let invariant_defs = ref IntSet.empty in
    let hoisted = ref [] in
    let hoisted_indices = ref IntSet.empty in
    let changed = ref true in
    while !changed do
      changed := false;
      for index = 0 to count - 1 do
        if IntSet.mem index nodes && not (IntSet.mem index !hoisted_indices) then
          let instr = cfg.Cfg.instrs.(index) in
          match instr_dest instr with
          | Some dest
            when (pure_hoistable_instr instr
                 ||
                 match instr with
                 | Ir.LoadGlobal (_, name) ->
                     (not loop_has_call)
                     && not (StringSet.mem name written_globals)
                 | _ -> false)
                 && single_definition def_counts dest
                 && List.for_all (operand_invariant defs !invariant_defs)
                      (instr_operands instr) ->
              hoisted := (index, instr) :: !hoisted;
              hoisted_indices := IntSet.add index !hoisted_indices;
              invariant_defs := IntSet.add dest !invariant_defs;
              changed := true
          | _ -> ()
      done
    done;
    if !hoisted = [] then None
    else
      let hoisted =
        !hoisted |> List.sort (fun (lhs, _) (rhs, _) -> compare lhs rhs) |> List.map snd
      in
      Some (header, !hoisted_indices, hoisted)
  in
  match List.find_map try_loop backedges with
  | None -> body
  | Some (header, hoisted_indices, hoisted) ->
      cfg.Cfg.instrs
      |> Array.to_list
      |> List.mapi (fun index instr -> (index, instr))
      |> List.filter_map (fun (index, instr) ->
             if IntSet.mem index hoisted_indices then None
             else if index = header then Some (hoisted @ [ instr ])
             else Some [ instr ])
      |> List.concat

let licm body =
  let rec fix body =
    let next = licm_once body in
    if next = body then body else fix next
  in
  fix body

let instr_def = function
  | Ir.LoadParam (dest, _) | Ir.Move (dest, _) | Ir.Unary (dest, _, _)
  | Ir.Binary (dest, _, _, _) | Ir.ShiftLeft (dest, _, _)
  | Ir.LoadGlobal (dest, _) ->
      Some dest
  | Ir.Call (dest, _, _) -> dest
  | Ir.StoreGlobal _ | Ir.Label _ | Ir.BranchZero _ | Ir.Jump _ | Ir.Return _ ->
      None

let add_def_count reg counts =
  let count = IntMap.find_opt reg counts |> Option.value ~default:0 in
  IntMap.add reg (count + 1) counts

let loop_def_counts cfg nodes =
  IntSet.fold
    (fun node counts ->
      match instr_def cfg.Cfg.instrs.(node) with
      | Some reg -> add_def_count reg counts
      | None -> counts)
    nodes IntMap.empty

let loop_def_count counts reg =
  IntMap.find_opt reg counts |> Option.value ~default:0

let iv_update_at cfg nodes index =
  match cfg.Cfg.instrs.(index) with
  | Ir.Binary (dest, Ast.Add, Ir.Reg iv, Ir.Imm step) when dest = iv ->
      Some (iv, step)
  | Ir.Binary (dest, Ast.Add, Ir.Imm step, Ir.Reg iv) when dest = iv ->
      Some (iv, step)
  | Ir.Binary (dest, Ast.Sub, Ir.Reg iv, Ir.Imm step)
    when dest = iv && step <> Int32.to_int Int32.min_int ->
      Some (iv, -step)
  | _ ->
      if
        index + 1 >= Array.length cfg.Cfg.instrs
        || not (IntSet.mem (index + 1) nodes)
      then None
      else
        match (cfg.Cfg.instrs.(index), cfg.Cfg.instrs.(index + 1)) with
        | ( Ir.Binary (tmp, Ast.Add, Ir.Reg iv, Ir.Imm step),
            Ir.Move (dest, Ir.Reg source) )
          when source = tmp && dest = iv ->
            Some (iv, step)
        | ( Ir.Binary (tmp, Ast.Add, Ir.Imm step, Ir.Reg iv),
            Ir.Move (dest, Ir.Reg source) )
          when source = tmp && dest = iv ->
            Some (iv, step)
        | ( Ir.Binary (tmp, Ast.Sub, Ir.Reg iv, Ir.Imm step),
            Ir.Move (dest, Ir.Reg source) )
          when source = tmp
               && dest = iv
               && step <> Int32.to_int Int32.min_int ->
            Some (iv, -step)
        | _ -> None

let loop_iv_updates cfg nodes =
  IntSet.fold
    (fun node updates ->
      match iv_update_at cfg nodes node with
      | Some (iv, step) -> (node, iv, step) :: updates
      | None -> updates)
    nodes []

let loop_mul_by_iv cfg nodes update_index iv =
  let add_mul scale node dest uses =
    let current = IntMap.find_opt scale uses |> Option.value ~default:[] in
    IntMap.add scale ((node, dest) :: current) uses
  in
  IntSet.fold
    (fun node uses ->
      if node >= update_index then uses
      else
        match cfg.Cfg.instrs.(node) with
        | Ir.Binary (dest, Ast.Mul, Ir.Reg reg, Ir.Imm scale)
          when reg = iv && scale <> 0 && scale <> 1 ->
            add_mul scale node dest uses
        | Ir.Binary (dest, Ast.Mul, Ir.Imm scale, Ir.Reg reg)
          when reg = iv && scale <> 0 && scale <> 1 ->
            add_mul scale node dest uses
        | Ir.ShiftLeft (dest, Ir.Reg reg, amount)
          when reg = iv && amount > 0 && amount < 31 ->
            add_mul (1 lsl amount) node dest uses
        | _ -> uses)
    nodes IntMap.empty

let replace_at index replacement replacements =
  IntMap.add index replacement replacements

let prepend_at index instrs inserts =
  let current = IntMap.find_opt index inserts |> Option.value ~default:[] in
  IntMap.add index (current @ instrs) inserts

let max_reg_operand_for_iv current = function
  | Ir.Imm _ -> current
  | Ir.Reg reg -> max current reg

let max_reg_instr_for_iv current = function
  | Ir.LoadParam (dest, _) | Ir.LoadGlobal (dest, _) -> max current dest
  | Ir.Move (dest, operand) | Ir.Unary (dest, _, operand)
  | Ir.ShiftLeft (dest, operand, _) ->
      max current dest |> fun current -> max_reg_operand_for_iv current operand
  | Ir.Binary (dest, _, lhs, rhs) ->
      max current dest
      |> fun current -> max_reg_operand_for_iv current lhs
      |> fun current -> max_reg_operand_for_iv current rhs
  | Ir.StoreGlobal (_, operand) | Ir.BranchZero (operand, _)
  | Ir.Return operand ->
      max_reg_operand_for_iv current operand
  | Ir.Call (dest, _, args) ->
      let current =
        match dest with
        | None -> current
        | Some reg -> max current reg
      in
      List.fold_left max_reg_operand_for_iv current args
  | Ir.Label _ | Ir.Jump _ -> current

let max_reg_body_for_iv body =
  List.fold_left max_reg_instr_for_iv (-1) body

let strength_reduce_iv_once body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let doms = dominators cfg in
  let backedges =
    List.init count (fun index ->
        cfg.Cfg.succs.(index)
        |> List.filter_map (fun succ ->
               if dominates doms succ index then Some (succ, index) else None))
    |> List.concat
  in
  let next_reg = ref (max_reg_body_for_iv body + 1) in
  let fresh () =
    let reg = !next_reg in
    incr next_reg;
    reg
  in
  let try_loop (header, latch) =
    let nodes = natural_loop cfg header latch in
    let def_counts = loop_def_counts cfg nodes in
    let updates =
      loop_iv_updates cfg nodes
      |> List.filter (fun (_, iv, step) ->
             step <> 0 && loop_def_count def_counts iv = 1)
    in
    let rec choose = function
      | [] -> None
      | (update_index, iv, step) :: rest -> (
          let muls = loop_mul_by_iv cfg nodes update_index iv in
          match IntMap.choose_opt muls with
          | None -> choose rest
          | Some (scale, _uses) ->
              let derived = fresh () in
              let delta = Int32.(to_int (mul (of_int step) (of_int scale))) in
              if delta = 0 then choose rest
              else Some (header, update_index, iv, scale, derived, delta, muls))
    in
    choose updates
  in
  match List.find_map try_loop backedges with
  | None -> body
  | Some (header, update_index, iv, scale, derived, delta, muls) ->
      let init = [ Ir.Binary (derived, Ast.Mul, Ir.Reg iv, Ir.Imm scale) ] in
      let bump = [ Ir.Binary (derived, Ast.Add, Ir.Reg derived, Ir.Imm delta) ] in
      let inserts = IntMap.empty |> prepend_at header init |> prepend_at update_index bump in
      let replacements =
        match IntMap.find_opt scale muls with
        | Some uses ->
            List.fold_left
              (fun replacements (node, dest) ->
                replace_at node (Ir.Move (dest, Ir.Reg derived)) replacements)
              IntMap.empty uses
        | None -> IntMap.empty
      in
      cfg.Cfg.instrs
      |> Array.to_list
      |> List.mapi (fun index instr -> (index, instr))
      |> List.concat_map (fun (index, instr) ->
             let before = IntMap.find_opt index inserts |> Option.value ~default:[] in
             let instr = IntMap.find_opt index replacements |> Option.value ~default:instr in
             before @ [ instr ])

let strength_reduce_iv body =
  let rec fix body =
    let next = strength_reduce_iv_once body in
    if next = body then body else fix next
  in
  fix body

let fits_imm12 value = value >= -2048 && value <= 2047

let has_at_most_two_bits value =
  let rec count bits value =
    if value = 0 || bits > 2 then bits
    else count (bits + (value land 1)) (value lsr 1)
  in
  value >= 0 && count 0 value <= 2

let cheap_mul_immediate value =
  if value = Int32.to_int Int32.min_int then false
  else
    let magnitude = abs value in
    magnitude <= 1
    || is_power_of_two magnitude
    || (magnitude < Int32.to_int Int32.max_int
       && is_power_of_two (magnitude + 1))
    || has_at_most_two_bits magnitude

let expensive_immediate op value =
  match op with
  | Ast.Add | Ast.Sub -> not (fits_imm12 value)
  | Ast.Mul -> not (cheap_mul_immediate value)
  | Ast.Div | Ast.Mod ->
      value = 0
      || value = Int32.to_int Int32.min_int
      || not (is_power_of_two (abs value))
  | Ast.Lt | Ast.Ge -> not (fits_imm12 value)
  | Ast.Le | Ast.Gt ->
      value = Int32.to_int Int32.max_int || not (fits_imm12 (value + 1))
  | Ast.Eq | Ast.Ne -> value <> 0
  | Ast.LAnd | Ast.LOr -> true

let loop_expensive_immediates cfg nodes =
  IntSet.fold
    (fun node counts ->
      let add value counts =
        let count = IntMap.find_opt value counts |> Option.value ~default:0 in
        IntMap.add value (count + 1) counts
      in
      match cfg.Cfg.instrs.(node) with
      | Ir.Binary (_, op, Ir.Imm value, Ir.Reg _)
        when expensive_immediate op value ->
          add value counts
      | Ir.Binary (_, op, Ir.Reg _, Ir.Imm value)
        when expensive_immediate op value ->
          add value counts
      | _ -> counts)
    nodes IntMap.empty

let materialize_loop_immediates_once processed body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let doms = dominators cfg in
  let next_reg = max_reg_body_for_iv body + 1 in
  let backedges =
    List.init count (fun index ->
        cfg.Cfg.succs.(index)
        |> List.filter_map (fun succ ->
               if dominates doms succ index then Some (succ, index) else None))
    |> List.concat
  in
  let candidate (header, latch) =
    let nodes = natural_loop cfg header latch in
    let header_label =
      match cfg.Cfg.instrs.(header) with
      | Ir.Label label -> Some label
      | _ -> None
    in
    let rec take count = function
      | _ when count = 0 -> []
      | [] -> []
      | value :: rest -> value :: take (count - 1) rest
    in
    let constants =
      loop_expensive_immediates cfg nodes |> IntMap.bindings
      |> List.filter (fun (_, count) -> count >= 3)
      |> List.sort (fun (_, lhs_count) (_, rhs_count) ->
             compare rhs_count lhs_count)
      |> take 4
    in
    match (header_label, constants) with
    | Some label, _ when StringSet.mem label processed -> None
    | _, [] | None, _ -> None
    | Some label, constants -> Some (header, label, nodes, constants)
  in
  match List.find_map candidate backedges with
  | None -> None
  | Some (header, header_label, nodes, constants) ->
      let regs =
        constants
        |> List.mapi (fun index (value, _) -> (value, next_reg + index))
        |> List.fold_left
             (fun regs (value, reg) -> IntMap.add value reg regs)
             IntMap.empty
      in
      let rewrite_operand op = function
        | Ir.Imm value as operand when expensive_immediate op value -> (
            match IntMap.find_opt value regs with
            | Some reg -> Ir.Reg reg
            | None -> operand)
        | operand -> operand
      in
      let rewrite = function
        | Ir.Binary (dest, op, lhs, rhs) ->
            Ir.Binary
              (dest, op, rewrite_operand op lhs, rewrite_operand op rhs)
        | instr -> instr
      in
      Some
        ( header_label,
          cfg.Cfg.instrs
          |> Array.to_list
          |> List.mapi (fun index instr ->
                 let loads =
                   if index = header then
                     constants
                     |> List.map (fun (value, _) ->
                            Ir.Move (IntMap.find value regs, Ir.Imm value))
                   else []
                 in
                 let instr =
                   if IntSet.mem index nodes then rewrite instr else instr
                 in
                 loads @ [ instr ])
          |> List.concat )

let materialize_loop_immediates body =
  let rec fix processed body =
    match materialize_loop_immediates_once processed body with
    | None -> body
    | Some (header_label, next) ->
        fix (StringSet.add header_label processed) next
  in
  fix StringSet.empty body

let promote_loop_globals_once body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let doms = dominators cfg in
  let backedges =
    List.init count (fun index ->
        cfg.Cfg.succs.(index)
        |> List.filter_map (fun succ ->
               if dominates doms succ index then Some (succ, index) else None))
    |> List.concat
  in
  let try_loop (header, latch) =
    let nodes = natural_loop cfg header latch in
    let exits =
      IntSet.fold
        (fun node exits ->
          List.fold_left
            (fun exits succ ->
              if IntSet.mem succ nodes then exits else IntSet.add succ exits)
            exits cfg.Cfg.succs.(node))
        nodes IntSet.empty
    in
    let exiting_nodes =
      IntSet.filter
        (fun node ->
          List.exists
            (fun succ -> not (IntSet.mem succ nodes))
            cfg.Cfg.succs.(node))
        nodes
    in
    let has_unsafe_control =
      IntSet.exists
        (fun node ->
          match cfg.Cfg.instrs.(node) with
          | Ir.Call _ | Ir.Return _ -> true
          | _ -> false)
        nodes
    in
    let written_globals =
      IntSet.fold
        (fun node globals ->
          match cfg.Cfg.instrs.(node) with
          | Ir.StoreGlobal (name, _) -> StringSet.add name globals
          | _ -> globals)
        nodes StringSet.empty
    in
    match
      ( cfg.Cfg.instrs.(header),
        cfg.Cfg.instrs.(latch),
        IntSet.elements exits,
        IntSet.elements exiting_nodes )
    with
    | ( Ir.Label _,
        Ir.BranchZero _,
        [ exit ],
        [ exiting_node ] )
      when exiting_node = latch
           && exit = latch + 1
           && exit < count
           && not has_unsafe_control
           && not (StringSet.is_empty written_globals) ->
        Some (header, latch, nodes, StringSet.elements written_globals)
    | _ -> None
  in
  match List.find_map try_loop backedges with
  | None -> body
  | Some (header, latch, nodes, globals) ->
      let next_reg = ref (max_reg_body_for_iv body + 1) in
      let caches =
        List.fold_left
          (fun caches name ->
            let cache = !next_reg in
            incr next_reg;
            StringMap.add name cache caches)
          StringMap.empty globals
      in
      let cache_for name =
        match StringMap.find_opt name caches with
        | Some cache -> cache
        | None -> Diagnostic.fail "internal error: missing promoted global"
      in
      let loads =
        List.map (fun name -> Ir.LoadGlobal (cache_for name, name)) globals
      in
      let stores =
        List.map
          (fun name -> Ir.StoreGlobal (name, Ir.Reg (cache_for name)))
          globals
      in
      cfg.Cfg.instrs
      |> Array.to_list
      |> List.mapi (fun index instr ->
             let instr =
               if IntSet.mem index nodes then
                 match instr with
                 | Ir.LoadGlobal (dest, name) when StringMap.mem name caches ->
                     Ir.Move (dest, Ir.Reg (cache_for name))
                 | Ir.StoreGlobal (name, operand) when StringMap.mem name caches ->
                     Ir.Move (cache_for name, operand)
                 | _ -> instr
               else instr
             in
             if index = header then loads @ [ instr ]
             else if index = latch then [ instr ] @ stores
             else [ instr ])
      |> List.concat

let promote_loop_globals body =
  let rec fix body =
    let next = promote_loop_globals_once body in
    if next = body then body else fix next
  in
  fix body

let loop_has_side_effect cfg nodes =
  IntSet.exists
    (fun node ->
      match cfg.Cfg.instrs.(node) with
      | Ir.StoreGlobal _ | Ir.Call _ | Ir.Return _ -> true
      | _ -> false)
    nodes

let loop_exits cfg nodes =
  IntSet.fold
    (fun node exits ->
      cfg.Cfg.succs.(node)
      |> List.fold_left
           (fun exits succ ->
             if IntSet.mem succ nodes then exits else IntSet.add succ exits)
           exits)
    nodes IntSet.empty

let eliminate_dead_loop_once body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let doms = dominators cfg in
  let liveness = Liveness.analyze cfg in
  let backedges =
    List.init count (fun index ->
        cfg.Cfg.succs.(index)
        |> List.filter_map (fun succ ->
               if dominates doms succ index then Some (succ, index) else None))
    |> List.concat
  in
  let dead_loop (header, latch) =
    let nodes = natural_loop cfg header latch in
    let defs = loop_defs cfg nodes in
    let exits = loop_exits cfg nodes in
    (not (loop_has_side_effect cfg nodes))
    &&
    (IntSet.is_empty exits
    || IntSet.for_all
         (fun exit ->
           IntSet.is_empty (IntSet.inter defs liveness.Liveness.live_in.(exit)))
         exits)
  in
  match List.find_map (fun edge -> if dead_loop edge then Some edge else None) backedges with
  | None -> body
  | Some (header, latch) ->
      let nodes = natural_loop cfg header latch in
      cfg.Cfg.instrs
      |> Array.to_list
      |> List.mapi (fun index instr -> (index, instr))
      |> List.filter_map (fun (index, instr) ->
             if IntSet.mem index nodes then None else Some instr)

let eliminate_dead_loops body =
  let rec fix body =
    let next = eliminate_dead_loop_once body in
    if next = body then body else fix next
  in
  fix body

let assignment_producer_dest = function
  | Ir.Move (dest, _) | Ir.Unary (dest, _, _) | Ir.Binary (dest, _, _, _)
  | Ir.ShiftLeft (dest, _, _) | Ir.LoadGlobal (dest, _) ->
      Some dest
  | Ir.Call (Some dest, _, _) -> Some dest
  | Ir.LoadParam _ | Ir.Call (None, _, _) | Ir.StoreGlobal _ | Ir.Label _
  | Ir.BranchZero _ | Ir.Jump _ | Ir.Return _ ->
      None

let retarget_assignment_producer dest = function
  | Ir.Move (_, operand) -> Ir.Move (dest, operand)
  | Ir.Unary (_, op, operand) -> Ir.Unary (dest, op, operand)
  | Ir.Binary (_, op, lhs, rhs) -> Ir.Binary (dest, op, lhs, rhs)
  | Ir.ShiftLeft (_, operand, amount) -> Ir.ShiftLeft (dest, operand, amount)
  | Ir.LoadGlobal (_, name) -> Ir.LoadGlobal (dest, name)
  | Ir.Call (Some _, name, args) -> Ir.Call (Some dest, name, args)
  | instr -> instr

let fold_assignment_temps_once body =
  let cfg = Cfg.of_instrs body in
  let liveness = Liveness.analyze cfg in
  let rec loop index acc = function
    | producer :: Ir.Move (dest, Ir.Reg source) :: rest -> (
        match assignment_producer_dest producer with
        | Some tmp
          when tmp = source
               && tmp <> dest
               && not
                    (Liveness.IntSet.mem tmp
                       liveness.Liveness.live_out.(index + 1)) ->
            loop (index + 2)
              (retarget_assignment_producer dest producer :: acc)
              rest
        | _ -> loop (index + 1) (producer :: acc) (Ir.Move (dest, Ir.Reg source) :: rest))
    | instr :: rest -> loop (index + 1) (instr :: acc) rest
    | [] -> List.rev acc
  in
  loop 0 [] body

let fold_assignment_temps body =
  let rec fix body =
    let next = fold_assignment_temps_once body in
    if next = body then body else fix next
  in
  fix body

let cleanup_control_flow body =
  body
  |> remove_redundant_jumps
  |> remove_unreachable_instrs
  |> remove_redundant_jumps
  |> remove_unused_labels

let optimize_body body =
  let rec fix body =
    let next =
      body
      |> fold_assignment_temps
      |> optimize_instrs
      |> rewrite_with_constants
      |> cleanup_control_flow
      |> global_cse
      |> licm
      |> promote_loop_globals
      |> strength_reduce_iv
      |> eliminate_dead_loops
      |> eliminate_dead_defs
      |> eliminate_dead_stores
      |> cleanup_control_flow
    in
    if next = body then body else fix next
  in
  fix body

let max_reg_operand current = function
  | Ir.Imm _ -> current
  | Ir.Reg reg -> max current reg

let max_reg_instr current = function
  | Ir.LoadParam (dest, _) -> max current dest
  | Ir.Move (dest, operand) | Ir.Unary (dest, _, operand)
  | Ir.ShiftLeft (dest, operand, _) ->
      max current dest |> fun current -> max_reg_operand current operand
  | Ir.Binary (dest, _, lhs, rhs) ->
      max current dest
      |> fun current -> max_reg_operand current lhs
      |> fun current -> max_reg_operand current rhs
  | Ir.LoadGlobal (dest, _) -> max current dest
  | Ir.StoreGlobal (_, operand) | Ir.BranchZero (operand, _)
  | Ir.Return operand ->
      max_reg_operand current operand
  | Ir.Call (dest, _, args) ->
      let current =
        match dest with
        | None -> current
        | Some reg -> max current reg
      in
      List.fold_left max_reg_operand current args
  | Ir.Label _ | Ir.Jump _ -> current

let max_reg_body body =
  List.fold_left max_reg_instr (-1) body

let rotatable_condition_instr = function
  | Ir.Move _ | Ir.Unary _ | Ir.Binary _ | Ir.ShiftLeft _ | Ir.LoadGlobal _ ->
      true
  | Ir.LoadParam _ | Ir.StoreGlobal _ | Ir.Call _ | Ir.Label _
  | Ir.BranchZero _ | Ir.Jump _ | Ir.Return _ ->
      false

let labels_in_body body =
  List.fold_left
    (fun labels -> function
      | Ir.Label label -> StringSet.add label labels
      | _ -> labels)
    StringSet.empty body

let rotate_simple_loops_body body =
  let next_reg = ref (max_reg_body body + 1) in
  let used_labels = ref (labels_in_body body) in
  let fresh_reg () =
    let reg = !next_reg in
    incr next_reg;
    reg
  in
  let rec fresh_label base suffix =
    let candidate = base ^ suffix in
    if StringSet.mem candidate !used_labels then fresh_label candidate "_next"
    else (
      used_labels := StringSet.add candidate !used_labels;
      candidate)
  in
  let split_condition instrs =
    let rec loop acc = function
      | Ir.BranchZero (Ir.Reg _ as condition, end_label) :: rest ->
          let condition_code = List.rev acc in
          if List.for_all rotatable_condition_instr condition_code then
            Some (condition_code, condition, end_label, rest)
          else None
      | instr :: rest when rotatable_condition_instr instr ->
          loop (instr :: acc) rest
      | _ -> None
    in
    loop [] instrs
  in
  let split_backedge condition_label end_label instrs =
    let rec loop acc = function
      | Ir.Jump target :: Ir.Label label :: rest
        when target = condition_label && label = end_label ->
          Some (List.rev acc, rest)
      | instr :: rest -> loop (instr :: acc) rest
      | [] -> None
    in
    loop [] instrs
  in
  let inverse_comparison = function
    | Ast.Lt -> Some Ast.Ge
    | Ast.Gt -> Some Ast.Le
    | Ast.Le -> Some Ast.Gt
    | Ast.Ge -> Some Ast.Lt
    | Ast.Eq -> Some Ast.Ne
    | Ast.Ne -> Some Ast.Eq
    | Ast.Add | Ast.Sub | Ast.Mul | Ast.Div | Ast.Mod | Ast.LAnd | Ast.LOr ->
        None
  in
  let repeat_condition condition_code condition repeat body_label =
    match (condition, List.rev condition_code) with
    | Ir.Reg condition_reg, Ir.Binary (dest, op, lhs, rhs) :: reversed_prefix
      when dest = condition_reg -> (
        match inverse_comparison op with
        | Some inverse ->
            List.rev reversed_prefix
            @ [ Ir.Binary (repeat, inverse, lhs, rhs);
                Ir.BranchZero (Ir.Reg repeat, body_label) ]
        | None ->
            condition_code
            @ [ Ir.Binary (repeat, Ast.Eq, condition, Ir.Imm 0);
                Ir.BranchZero (Ir.Reg repeat, body_label) ])
    | _ ->
        condition_code
        @ [ Ir.Binary (repeat, Ast.Eq, condition, Ir.Imm 0);
            Ir.BranchZero (Ir.Reg repeat, body_label) ]
  in
  let rec rotate = function
    | Ir.Label condition_label :: rest as instrs -> (
        match split_condition rest with
        | Some (condition_code, condition, end_label, after_condition) -> (
            match split_backedge condition_label end_label after_condition with
            | Some (loop_body, after_loop) ->
                let body_label = fresh_label condition_label "_rotated_body" in
                let repeat = fresh_reg () in
                let rotated_body = rotate loop_body in
                Ir.Label condition_label
                :: (condition_code
                   @ [ Ir.BranchZero (condition, end_label); Ir.Label body_label ]
                   @ rotated_body
                   @ repeat_condition condition_code condition repeat body_label
                   @ [ Ir.Label end_label ]
                   @ rotate after_loop)
            | None -> (
                match instrs with
                | instr :: rest -> instr :: rotate rest
                | [] -> []))
        | None -> (
            match instrs with
            | instr :: rest -> instr :: rotate rest
            | [] -> []))
    | instr :: rest -> instr :: rotate rest
    | [] -> []
  in
  rotate body

let static_loop_trip_count inverse_op start bound step =
  let start = Int64.of_int start in
  let bound = Int64.of_int bound in
  let step = Int64.of_int step in
  let ceil_div positive stride =
    Int64.div Int64.(add positive (sub stride 1L)) stride
  in
  let trip =
    if step > 0L then
      let distance =
        match inverse_op with
        | Ast.Ge -> Int64.sub bound start
        | Ast.Gt -> Int64.add (Int64.sub bound start) 1L
        | _ -> 0L
      in
      if distance <= 0L then 0L else ceil_div distance step
    else if step < 0L then
      let stride = Int64.neg step in
      let distance =
        match inverse_op with
        | Ast.Le -> Int64.sub start bound
        | Ast.Lt -> Int64.add (Int64.sub start bound) 1L
        | _ -> 0L
      in
      if distance <= 0L then 0L else ceil_div distance stride
    else 0L
  in
  let final_value = Int64.add start (Int64.mul trip step) in
  if
    trip <= 0L
    || final_value < Int64.of_int32 Int32.min_int
    || final_value > Int64.of_int32 Int32.max_int
  then None
  else Some trip

let unrollable_loop_instr = function
  | Ir.Move _ | Ir.Unary _ | Ir.Binary _ | Ir.ShiftLeft _
  | Ir.LoadGlobal _ | Ir.StoreGlobal _ ->
      true
  | Ir.LoadParam _ | Ir.Call _ | Ir.Label _ | Ir.BranchZero _ | Ir.Jump _
  | Ir.Return _ ->
      false

let linear_update = function
  | Ir.Binary (dest, Ast.Add, Ir.Reg source, Ir.Imm step)
    when dest = source ->
      Some (dest, step)
  | Ir.Binary (dest, Ast.Add, Ir.Imm step, Ir.Reg source)
    when dest = source ->
      Some (dest, step)
  | Ir.Binary (dest, Ast.Sub, Ir.Reg source, Ir.Imm step)
    when dest = source && step <> Int32.to_int Int32.min_int ->
      Some (dest, -step)
  | _ -> None

type linear_reduction = {
  accumulator : int;
  operands : Ir.operand list;
  updates : int IntMap.t;
}

let split_linear_reduction iteration_body =
  let add_step current = function
    | Ir.Binary (dest, Ast.Add, Ir.Reg lhs, operand) when lhs = current ->
        Some (dest, operand)
    | Ir.Binary (dest, Ast.Add, operand, Ir.Reg rhs) when rhs = current ->
        Some (dest, operand)
    | _ -> None
  in
  let rec follow_chain accumulator current operands = function
    | instr :: rest -> (
        match add_step current instr with
        | Some (dest, operand) ->
            follow_chain accumulator dest (operand :: operands) rest
        | None ->
            if current = accumulator then
              Some (List.rev operands, instr :: rest)
            else None)
    | [] ->
        if current = accumulator then Some (List.rev operands, []) else None
  in
  let reduction_chain =
    match iteration_body with
    | Ir.Binary (dest, Ast.Add, Ir.Reg lhs, Ir.Reg rhs) :: rest ->
        [ (lhs, Ir.Reg rhs); (rhs, Ir.Reg lhs) ]
        |> List.find_map (fun (accumulator, operand) ->
               follow_chain accumulator dest [ operand ] rest
               |> Option.map (fun (operands, rest) ->
                      (accumulator, operands, rest)))
    | Ir.Binary (dest, Ast.Add, Ir.Reg lhs, (Ir.Imm _ as operand)) :: rest ->
        follow_chain lhs dest [ operand ] rest
        |> Option.map (fun (operands, rest) -> (lhs, operands, rest))
    | Ir.Binary (dest, Ast.Add, (Ir.Imm _ as operand), Ir.Reg rhs) :: rest ->
        follow_chain rhs dest [ operand ] rest
        |> Option.map (fun (operands, rest) -> (rhs, operands, rest))
    | _ -> None
  in
  reduction_chain

let collect_linear_updates instrs =
  List.fold_left
    (fun updates instr ->
      match (updates, linear_update instr) with
      | Some updates, Some (reg, step) when not (IntMap.mem reg updates) ->
          Some (IntMap.add reg step updates)
      | _ -> None)
    (Some IntMap.empty) instrs

let analyze_linear_reduction iv iteration_body =
  match split_linear_reduction iteration_body with
  | None -> None
  | Some (accumulator, operands, update_instrs) ->
      let updates = collect_linear_updates update_instrs in
      (match updates with
      | None -> None
      | Some updates
        when operands = []
             || IntMap.mem accumulator updates
             || not (IntMap.mem iv updates)
             || List.exists
                  (function
                    | Ir.Reg reg -> reg = accumulator
                    | Ir.Imm _ -> false)
                  operands ->
          None
      | Some updates -> Some { accumulator; operands; updates })

let analyze_linear_reductions iv iteration_body =
  let rec collect seen reductions instrs =
    match instrs with
    | instr :: _ when Option.is_some (linear_update instr) ->
        finish reductions instrs
    | _ -> (
        match split_linear_reduction instrs with
        | Some (accumulator, operands, rest)
          when operands <> [] && not (IntSet.mem accumulator seen) ->
            collect (IntSet.add accumulator seen)
              ((accumulator, operands) :: reductions) rest
        | _ -> finish reductions instrs)
  and finish reductions instrs =
    match collect_linear_updates instrs with
    | None -> None
    | Some updates when not (IntMap.mem iv updates) -> None
    | Some updates ->
        let accumulators =
          List.fold_left
            (fun set (accumulator, _) -> IntSet.add accumulator set)
            IntSet.empty reductions
        in
        let valid_reduction (accumulator, operands) =
          not (IntMap.mem accumulator updates)
          && List.for_all
               (function
                 | Ir.Imm _ -> true
                 | Ir.Reg reg -> not (IntSet.mem reg accumulators))
               operands
        in
        if reductions <> [] && List.for_all valid_reduction reductions then
          Some
            ( List.rev_map
                (fun (accumulator, operands) ->
                  { accumulator; operands; updates })
                reductions,
              updates )
        else None
  in
  collect IntSet.empty [] iteration_body

let summarize_unrolled_body ?(use_shift = true) fresh_reg factor iv
    iteration_body =
  match analyze_linear_reduction iv iteration_body with
  | None -> None
  | Some { accumulator; operands; updates } ->
      let shift = log2 factor in
      let triangular = factor * (factor - 1) / 2 in
      let offset =
        List.fold_left
          (fun offset -> function
            | Ir.Imm value -> offset + (factor * value)
            | Ir.Reg reg ->
                let step =
                  IntMap.find_opt reg updates |> Option.value ~default:0
                in
                offset + (triangular * step))
          0 operands
        |> i32
      in
      let contributions =
        operands
        |> List.filter_map (function
             | Ir.Imm _ -> None
             | Ir.Reg reg ->
                 let step =
                   IntMap.find_opt reg updates |> Option.value ~default:0
                 in
                 let shift_operand =
                   use_shift || (step >= -1 && step <= 1)
                 in
                 let scale_instrs, scaled =
                   if shift_operand then
                     let scaled = fresh_reg () in
                     ([ Ir.ShiftLeft (scaled, Ir.Reg reg, shift) ], scaled)
                   else
                     let rec double current remaining instrs =
                       if remaining = 0 then (List.rev instrs, current)
                       else
                         let doubled = fresh_reg () in
                         double doubled (remaining - 1)
                           (Ir.Binary
                              ( doubled,
                                Ast.Add,
                                Ir.Reg current,
                                Ir.Reg current )
                           :: instrs)
                     in
                     double reg shift []
                 in
                 Some
                   (scale_instrs
                   @ [ Ir.Binary
                         ( accumulator,
                           Ast.Add,
                           Ir.Reg accumulator,
                           Ir.Reg scaled ) ]))
        |> List.concat
      in
      let add_offset =
        if offset = 0 then []
        else
          [ Ir.Binary
              (accumulator, Ast.Add, Ir.Reg accumulator, Ir.Imm offset) ]
      in
      let aggregated_updates =
        updates |> IntMap.bindings
        |> List.map (fun (reg, step) ->
               Ir.Binary
                 (reg, Ast.Add, Ir.Reg reg, Ir.Imm (i32 (step * factor))))
      in
      Some (contributions @ add_offset @ aggregated_updates)

let unroll_static_loops_once full_unroll_labels body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let doms = dominators cfg in
  let def_counts = definition_counts body in
  let next_reg = ref (max_reg_body body + 1) in
  let fresh_reg () =
    let reg = !next_reg in
    incr next_reg;
    reg
  in
  let used_labels = ref (labels_in_body body) in
  let label_counter = ref 0 in
  let rec fresh_label base suffix =
    let candidate = Printf.sprintf "%s%s_%d" base suffix !label_counter in
    incr label_counter;
    if StringSet.mem candidate !used_labels then fresh_label base suffix
    else (
      used_labels := StringSet.add candidate !used_labels;
      candidate)
  in
  let find_start header iv =
    let rec search index =
      if index < 0 then None
      else
        match instr_def cfg.Cfg.instrs.(index) with
        | Some dest when dest = iv -> (
            match cfg.Cfg.instrs.(index) with
            | Ir.Move (_, Ir.Imm start) -> Some start
            | _ -> None)
        | _ -> search (index - 1)
    in
    search (header - 1)
  in
  let update_step iv = function
    | Ir.Binary (dest, Ast.Add, Ir.Reg source, Ir.Imm step)
      when dest = iv && source = iv && step > 0 ->
        Some step
    | Ir.Binary (dest, Ast.Add, Ir.Imm step, Ir.Reg source)
      when dest = iv && source = iv && step > 0 ->
        Some step
    | Ir.Binary (dest, Ast.Sub, Ir.Reg source, Ir.Imm step)
      when dest = iv && source = iv && step > 0 ->
        Some (-step)
    | _ -> None
  in
  let choose_factor trip body_size =
    if body_size <= 10 && trip >= 8L then Some 8
    else if body_size <= 20 && trip >= 4L then Some 4
    else if body_size <= 30 && trip >= 2L then Some 2
    else None
  in
  let should_fully_unroll trip body_size =
    trip <= 16L
    && Int64.mul trip (Int64.of_int body_size) <= 160L
  in
  let control_flow_unrollable iteration_body =
    let labels = labels_in_body iteration_body in
    let label_positions =
      iteration_body
      |> List.mapi (fun index -> function
           | Ir.Label label -> Some (label, index)
           | _ -> None)
      |> List.filter_map Fun.id
      |> List.fold_left
           (fun positions (label, index) ->
             StringMap.add label index positions)
           StringMap.empty
    in
    iteration_body
    |> List.mapi (fun index instr -> (index, instr))
    |> List.for_all (fun (index, instr) ->
           match instr with
           | Ir.Move _ | Ir.Unary _ | Ir.Binary _ | Ir.ShiftLeft _
           | Ir.LoadGlobal _ | Ir.StoreGlobal _ | Ir.Label _ ->
               true
           | Ir.BranchZero (_, target) | Ir.Jump target -> (
               match StringMap.find_opt target label_positions with
               | Some target_index ->
                   StringSet.mem target labels && target_index > index
               | None -> false)
           | Ir.LoadParam _ | Ir.Call _ | Ir.Return _ -> false)
  in
  let clone_iteration iteration_body =
    let label_map =
      StringSet.fold
        (fun label labels ->
          StringMap.add label (fresh_label label "_fully_unrolled") labels)
        (labels_in_body iteration_body) StringMap.empty
    in
    let rewrite_label label =
      StringMap.find_opt label label_map |> Option.value ~default:label
    in
    List.map
      (function
        | Ir.Label label -> Ir.Label (rewrite_label label)
        | Ir.BranchZero (operand, label) ->
            Ir.BranchZero (operand, rewrite_label label)
        | Ir.Jump label -> Ir.Jump (rewrite_label label)
        | instr -> instr)
      iteration_body
  in
  let candidate header latch =
    if latch - header < 3 then None
    else
      let body_size = latch - header - 2 in
      let iteration_body =
        Array.sub cfg.Cfg.instrs (header + 1) body_size |> Array.to_list
      in
      let straight_line =
        List.for_all unrollable_loop_instr iteration_body
      in
      let safe_control_flow = control_flow_unrollable iteration_body in
      match
        ( cfg.Cfg.instrs.(header),
          List.rev iteration_body,
          cfg.Cfg.instrs.(latch - 1),
          cfg.Cfg.instrs.(latch) )
      with
      | ( Ir.Label header_label,
          update :: _,
          Ir.Binary (condition, inverse_op, Ir.Reg iv, Ir.Imm bound),
          Ir.BranchZero (Ir.Reg branch_condition, target) )
        when condition = branch_condition
             && target = header_label
             && (straight_line || safe_control_flow) ->
          let iv_definitions =
            List.fold_left
              (fun definitions instr ->
                match instr_def instr with
                | Some dest when dest = iv -> definitions + 1
                | _ -> definitions)
              0 iteration_body
          in
          if
            iv_definitions <> 1
            || Option.value (IntMap.find_opt iv def_counts) ~default:0 <> 2
          then None
          else (
            match (update_step iv update, find_start header iv) with
            | Some step, Some start -> (
                match static_loop_trip_count inverse_op start bound step with
                | Some trip -> (
                    if
                      should_fully_unroll trip body_size
                      && StringSet.mem header_label full_unroll_labels
                    then
                      let expanded =
                        List.init (Int64.to_int trip) (fun _ ->
                            clone_iteration iteration_body)
                        |> List.concat
                      in
                      Some (latch, [ cfg.Cfg.instrs.(header) ] @ expanded)
                    else if straight_line then
                      match choose_factor trip body_size with
                      | Some factor ->
                        let remainder =
                          Int64.rem trip (Int64.of_int factor) |> Int64.to_int
                        in
                        let peeled =
                          List.init remainder (fun _ -> iteration_body)
                          |> List.concat
                        in
                        let expanded =
                          match
                            summarize_unrolled_body fresh_reg factor iv
                              iteration_body
                          with
                          | Some summarized -> summarized
                          | None ->
                              List.init factor (fun _ -> iteration_body)
                              |> List.concat
                        in
                        let group_label =
                          if remainder = 0 then header_label
                          else fresh_label header_label "_static_grouped"
                        in
                        let group_header =
                          if remainder = 0 then [] else [ Ir.Label group_label ]
                        in
                        Some
                          ( latch,
                            [ cfg.Cfg.instrs.(header) ]
                            @ peeled
                            @ group_header
                            @ expanded
                            @ [ cfg.Cfg.instrs.(latch - 1);
                                Ir.BranchZero
                                  (Ir.Reg branch_condition, group_label) ] )
                      | None -> None
                    else None)
                | None -> None)
            | _ -> None)
      | _ -> None
  in
  let replacements =
    List.init count (fun index ->
        cfg.Cfg.succs.(index)
        |> List.filter_map (fun header ->
               if dominates doms header index then
                 match candidate header index with
                 | Some replacement -> Some (header, replacement)
                 | None -> None
               else None))
    |> List.concat
    |> List.fold_left
         (fun replacements (header, replacement) ->
           IntMap.add header replacement replacements)
         IntMap.empty
  in
  let rec rebuild index acc =
    if index >= count then List.rev acc
    else
      match IntMap.find_opt index replacements with
      | Some (latch, replacement) ->
          rebuild (latch + 1) (List.rev_append replacement acc)
      | None -> rebuild (index + 1) (cfg.Cfg.instrs.(index) :: acc)
  in
  rebuild 0 []

let unroll_static_loops body =
  let cfg = Cfg.of_instrs body in
  let doms = dominators cfg in
  let backedges =
    cfg.Cfg.succs
    |> Array.to_list
    |> List.mapi (fun index succs ->
           succs
           |> List.filter_map (fun header ->
                  if dominates doms header index then Some (header, index)
                  else None))
    |> List.concat
  in
  let loops =
    List.map
      (fun (header, latch) ->
        (header, latch, natural_loop cfg header latch))
      backedges
  in
  let full_unroll_labels =
    List.fold_left
      (fun labels (header, latch, _) ->
        let nested =
          List.exists
            (fun (outer_header, _, outer_nodes) ->
              outer_header <> header
              && IntSet.mem header outer_nodes
              && IntSet.mem latch outer_nodes)
            loops
        in
        if not nested then labels
        else
          match cfg.Cfg.instrs.(header) with
          | Ir.Label label -> StringSet.add label labels
          | _ -> labels)
      StringSet.empty loops
  in
  let rec fix body =
    let next = unroll_static_loops_once full_unroll_labels body in
    if next = body then body else fix (optimize_body next)
  in
  fix body

let close_linear_loops body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let doms = dominators cfg in
  let def_counts = definition_counts body in
  let next_reg = ref (max_reg_body body + 1) in
  let fresh_reg () =
    let reg = !next_reg in
    incr next_reg;
    reg
  in
  let used_labels = ref (labels_in_body body) in
  let label_counter = ref 0 in
  let rec fresh_label base suffix =
    let candidate =
      Printf.sprintf "%s%s_%d" base suffix !label_counter
    in
    incr label_counter;
    if StringSet.mem candidate !used_labels then fresh_label base suffix
    else (
      used_labels := StringSet.add candidate !used_labels;
      candidate)
  in
  let flip_comparison = function
    | Ast.Lt -> Some Ast.Gt
    | Ast.Gt -> Some Ast.Lt
    | Ast.Le -> Some Ast.Ge
    | Ast.Ge -> Some Ast.Le
    | Ast.Eq -> Some Ast.Eq
    | Ast.Ne -> Some Ast.Ne
    | Ast.Add | Ast.Sub | Ast.Mul | Ast.Div | Ast.Mod | Ast.LAnd | Ast.LOr ->
        None
  in
  let normalize_comparison iv op lhs rhs =
    match (lhs, rhs) with
    | Ir.Reg lhs, bound when lhs = iv && bound <> Ir.Reg iv ->
        Some (op, bound)
    | bound, Ir.Reg rhs when rhs = iv && bound <> Ir.Reg iv ->
        flip_comparison op |> Option.map (fun op -> (op, bound))
    | _ -> None
  in
  let loop_direction step inverse_op =
    if step > 0 && (inverse_op = Ast.Ge || inverse_op = Ast.Gt) then
      Some true
    else if step < 0 && (inverse_op = Ast.Le || inverse_op = Ast.Lt) then
      Some false
    else None
  in
  let scale_by_constant operand constant =
    let constant = i32 constant in
    if constant = 0 then ([], Ir.Imm 0)
    else if constant = 1 then ([], operand)
    else if constant = -1 then
      let dest = fresh_reg () in
      ([ Ir.Unary (dest, Ast.Neg, operand) ], Ir.Reg dest)
    else
      let magnitude =
        if constant = Int32.to_int Int32.min_int then None
        else Some (abs constant)
      in
      match magnitude with
      | Some magnitude when is_power_of_two magnitude ->
          let rec double current remaining instrs =
            if remaining = 0 then (List.rev instrs, Ir.Reg current)
            else
              let doubled = fresh_reg () in
              double doubled (remaining - 1)
                (Ir.Binary
                   (doubled, Ast.Add, Ir.Reg current, Ir.Reg current)
                :: instrs)
          in
          let source, prefix =
            match operand with
            | Ir.Reg reg -> (reg, [])
            | Ir.Imm value ->
                let reg = fresh_reg () in
                (reg, [ Ir.Move (reg, Ir.Imm value) ])
          in
          let doubled, scaled = double source (log2 magnitude) [] in
          if constant > 0 then (prefix @ doubled, scaled)
          else
            let negated = fresh_reg () in
            ( prefix @ doubled @ [ Ir.Unary (negated, Ast.Neg, scaled) ],
              Ir.Reg negated )
      | _ ->
          let dest = fresh_reg () in
          ( [ Ir.Binary (dest, Ast.Mul, operand, Ir.Imm constant) ],
            Ir.Reg dest )
  in
  let operand_sum operands =
    let immediate, regs =
      List.fold_left
        (fun (immediate, regs) -> function
          | Ir.Imm value -> (immediate + value, regs)
          | Ir.Reg reg -> (immediate, reg :: regs))
        (0, []) operands
    in
    let immediate = i32 immediate in
    match List.rev regs with
    | [] -> ([], Ir.Imm immediate)
    | [ reg ] when immediate = 0 -> ([], Ir.Reg reg)
    | first :: rest ->
        let sum = fresh_reg () in
        let additions =
          List.map
            (fun reg ->
              Ir.Binary (sum, Ast.Add, Ir.Reg sum, Ir.Reg reg))
            rest
        in
        let add_immediate =
          if immediate = 0 then []
          else [ Ir.Binary (sum, Ast.Add, Ir.Reg sum, Ir.Imm immediate) ]
        in
        (Ir.Move (sum, Ir.Reg first) :: additions @ add_immediate, Ir.Reg sum)
  in
  let analyze_linear_loop iv iteration_body =
    match analyze_linear_reductions iv iteration_body with
    | Some (reductions, updates) -> Some (reductions, updates)
    | None ->
        let updates = collect_linear_updates iteration_body in
        (match updates with
        | Some updates when IntMap.mem iv updates ->
            Some ([], updates)
        | _ -> None)
  in
  let candidate header latch =
    if latch - header < 3 then None
    else
      let body_size = latch - header - 2 in
      let iteration_body =
        Array.sub cfg.Cfg.instrs (header + 1) body_size |> Array.to_list
      in
      match
        ( cfg.Cfg.instrs.(header),
          List.rev iteration_body,
          cfg.Cfg.instrs.(latch - 1),
          cfg.Cfg.instrs.(latch) )
      with
      | ( Ir.Label header_label,
          update :: _,
          Ir.Binary (condition, comparison, lhs, rhs),
          Ir.BranchZero (Ir.Reg branch_condition, target) )
        when condition = branch_condition && target = header_label -> (
          match linear_update update with
          | Some (iv, step)
            when step <> 0
                 && step <> Int32.to_int Int32.min_int
                 && Option.value (IntMap.find_opt iv def_counts) ~default:0 = 2
                 &&
                 List.fold_left
                   (fun definitions instr ->
                     match instr_def instr with
                     | Some dest when dest = iv -> definitions + 1
                     | _ -> definitions)
                   0 iteration_body
                 = 1 -> (
              match
                ( normalize_comparison iv comparison lhs rhs,
                  analyze_linear_loop iv iteration_body )
              with
              | ( Some (inverse_op, bound),
                  Some (reductions, updates) )
                when
                  (match bound with
                  | Ir.Imm _ -> true
                  | Ir.Reg bound -> single_definition def_counts bound) -> (
                  match loop_direction step inverse_op with
                  | None -> None
                  | Some ascending ->
                      let bound_code, bound =
                        match bound with
                        | Ir.Reg _ -> ([], bound)
                        | Ir.Imm value ->
                            let bound_reg = fresh_reg () in
                            ([ Ir.Move (bound_reg, Ir.Imm value) ], Ir.Reg bound_reg)
                      in
                      let inclusive =
                        inverse_op = Ast.Gt || inverse_op = Ast.Lt
                      in
                      let stride = abs step in
                      let distance = fresh_reg () in
                      let lhs, rhs =
                        if ascending then (bound, Ir.Reg iv)
                        else (Ir.Reg iv, bound)
                      in
                      let distance_code =
                        [ Ir.Binary (distance, Ast.Sub, lhs, rhs) ]
                      in
                      let trip, trip_code =
                        if stride = 1 && not inclusive then
                          (distance, [])
                        else if stride = 1 then
                          let trip = fresh_reg () in
                          ( trip,
                            [ Ir.Binary
                                (trip, Ast.Add, Ir.Reg distance, Ir.Imm 1) ] )
                        else if inclusive then
                          let quotient = fresh_reg () in
                          let trip = fresh_reg () in
                          ( trip,
                            [ Ir.Binary
                                ( quotient,
                                  Ast.Div,
                                  Ir.Reg distance,
                                  Ir.Imm stride );
                              Ir.Binary
                                (trip, Ast.Add, Ir.Reg quotient, Ir.Imm 1) ] )
                        else
                          let quotient = fresh_reg () in
                          let remainder = fresh_reg () in
                          let has_remainder = fresh_reg () in
                          let trip = fresh_reg () in
                          ( trip,
                            [ Ir.Binary
                                ( quotient,
                                  Ast.Div,
                                  Ir.Reg distance,
                                  Ir.Imm stride );
                              Ir.Binary
                                ( remainder,
                                  Ast.Mod,
                                  Ir.Reg distance,
                                  Ir.Imm stride );
                              Ir.Binary
                                ( has_remainder,
                                  Ast.Ne,
                                  Ir.Reg remainder,
                                  Ir.Imm 0 );
                              Ir.Binary
                                ( trip,
                                  Ast.Add,
                                  Ir.Reg quotient,
                                  Ir.Reg has_remainder ) ] )
                      in
                      let safe = fresh_reg () in
                      let label_base =
                        ".L_closed_form" ^ header_label
                      in
                      let fallback_label =
                        fresh_label label_base "_fallback"
                      in
                      let done_label = fresh_label label_base "_done" in
                      let range_delta =
                        if inclusive then stride else stride - 1
                      in
                      let range_threshold =
                        if ascending then
                          Int32.to_int Int32.max_int - range_delta
                        else Int32.to_int Int32.min_int + range_delta
                      in
                      let range_guard =
                        if range_delta = 0 then []
                        else
                          let range_safe = fresh_reg () in
                          let range_op =
                            if ascending then Ast.Le else Ast.Ge
                          in
                          [ Ir.Binary
                              ( range_safe,
                                range_op,
                                bound,
                                Ir.Imm range_threshold );
                            Ir.BranchZero
                              (Ir.Reg range_safe, fallback_label) ]
                      in
                      let trip_safe_operand, trip_safe_op =
                        if stride = 1 && inclusive then
                          (Ir.Reg trip, Ast.Gt)
                        else if inclusive then
                          (Ir.Reg distance, Ast.Ge)
                        else (Ir.Reg distance, Ast.Gt)
                      in
                      let safety_code =
                        bound_code @ distance_code @ range_guard @ trip_code
                        @ [ Ir.Binary
                              ( safe,
                                trip_safe_op,
                                trip_safe_operand,
                                Ir.Imm 0 );
                            Ir.BranchZero
                              (Ir.Reg safe, fallback_label) ]
                      in
                      let reduction_code =
                        reductions
                        |> List.concat_map
                             (fun { accumulator; operands; _ } ->
                            let base_code, base = operand_sum operands in
                            let base_scale, base_contribution =
                              match base with
                              | Ir.Imm value ->
                                  scale_by_constant (Ir.Reg trip) value
                              | Ir.Reg _ ->
                                  let contribution = fresh_reg () in
                                  ( [ Ir.Binary
                                        ( contribution,
                                          Ast.Mul,
                                          Ir.Reg trip,
                                          base ) ],
                                    Ir.Reg contribution )
                            in
                            let slope =
                              List.fold_left
                                (fun slope -> function
                                  | Ir.Imm _ -> slope
                                  | Ir.Reg reg ->
                                      slope
                                      + (IntMap.find_opt reg updates
                                        |> Option.value ~default:0))
                                0 operands
                              |> i32
                            in
                            let triangular_code, slope_contribution =
                              if slope = 0 then ([], Ir.Imm 0)
                              else
                                let half = fresh_reg () in
                                let twice_half = fresh_reg () in
                                let parity = fresh_reg () in
                                let adjusted = fresh_reg () in
                                let triangular = fresh_reg () in
                                let scaled_code, scaled =
                                  scale_by_constant (Ir.Reg triangular) slope
                                in
                                ( [ Ir.Binary
                                      (half, Ast.Div, Ir.Reg trip, Ir.Imm 2);
                                    Ir.ShiftLeft
                                      (twice_half, Ir.Reg half, 1);
                                    Ir.Binary
                                      ( parity,
                                        Ast.Sub,
                                        Ir.Reg trip,
                                        Ir.Reg twice_half );
                                    Ir.Binary
                                      ( adjusted,
                                        Ast.Sub,
                                        Ir.Reg trip,
                                        Ir.Imm 1 );
                                    Ir.Binary
                                      ( adjusted,
                                        Ast.Add,
                                        Ir.Reg adjusted,
                                        Ir.Reg parity );
                                    Ir.Binary
                                      ( triangular,
                                        Ast.Mul,
                                        Ir.Reg half,
                                        Ir.Reg adjusted ) ]
                                  @ scaled_code,
                                  scaled )
                            in
                            let add_contribution operand =
                              match operand with
                              | Ir.Imm 0 -> []
                              | operand ->
                                  [ Ir.Binary
                                      ( accumulator,
                                        Ast.Add,
                                        Ir.Reg accumulator,
                                        operand ) ]
                            in
                            base_code @ base_scale
                            @ add_contribution base_contribution
                            @ triangular_code
                            @ add_contribution slope_contribution)
                      in
                      let update_code =
                        updates |> IntMap.bindings
                        |> List.concat_map (fun (reg, step) ->
                               if step = 1 then
                                 [ Ir.Binary
                                     ( reg,
                                       Ast.Add,
                                       Ir.Reg reg,
                                       Ir.Reg trip ) ]
                               else if step = -1 then
                                 [ Ir.Binary
                                     ( reg,
                                       Ast.Sub,
                                       Ir.Reg reg,
                                       Ir.Reg trip ) ]
                               else
                                 let scale_code, scaled =
                                   scale_by_constant (Ir.Reg trip) step
                                 in
                                 scale_code
                                 @ [ Ir.Binary
                                       ( reg,
                                         Ast.Add,
                                         Ir.Reg reg,
                                         scaled ) ])
                      in
                      let fast_path =
                        reduction_code @ update_code
                      in
                      Some
                        ( latch,
                          [ Ir.Label header_label ]
                          @ safety_code
                          @ fast_path
                          @ [ Ir.Jump done_label;
                              Ir.Label fallback_label ]
                          @ iteration_body
                          @ [ cfg.Cfg.instrs.(latch - 1);
                              Ir.BranchZero
                                (Ir.Reg branch_condition, fallback_label);
                              Ir.Label done_label ] ))
              | _ -> None)
          | _ -> None)
      | _ -> None
  in
  let replacements =
    List.init count (fun index ->
        cfg.Cfg.succs.(index)
        |> List.filter_map (fun header ->
               if dominates doms header index then
                 match candidate header index with
                 | Some replacement -> Some (header, replacement)
                 | None -> None
               else None))
    |> List.concat
    |> List.fold_left
         (fun replacements (header, replacement) ->
           IntMap.add header replacement replacements)
         IntMap.empty
  in
  let rec rebuild index acc =
    if index >= count then List.rev acc
    else
      match IntMap.find_opt index replacements with
      | Some (latch, replacement) ->
          rebuild (latch + 1) (List.rev_append replacement acc)
      | None -> rebuild (index + 1) (cfg.Cfg.instrs.(index) :: acc)
  in
  rebuild 0 []

let unroll_dynamic_loops body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let doms = dominators cfg in
  let def_counts = definition_counts body in
  let next_reg = ref (max_reg_body body + 1) in
  let fresh_reg () =
    let reg = !next_reg in
    incr next_reg;
    reg
  in
  let used_labels = ref (labels_in_body body) in
  let label_counter = ref 0 in
  let rec fresh_label base suffix =
    let candidate =
      Printf.sprintf "%s%s_%d" base suffix !label_counter
    in
    incr label_counter;
    if StringSet.mem candidate !used_labels then fresh_label base suffix
    else (
      used_labels := StringSet.add candidate !used_labels;
      candidate)
  in
  let flip_comparison = function
    | Ast.Lt -> Some Ast.Gt
    | Ast.Gt -> Some Ast.Lt
    | Ast.Le -> Some Ast.Ge
    | Ast.Ge -> Some Ast.Le
    | Ast.Eq -> Some Ast.Eq
    | Ast.Ne -> Some Ast.Ne
    | Ast.Add | Ast.Sub | Ast.Mul | Ast.Div | Ast.Mod | Ast.LAnd | Ast.LOr ->
        None
  in
  let normalize_comparison iv op lhs rhs =
    match (lhs, rhs) with
    | Ir.Reg lhs, Ir.Reg bound when lhs = iv && bound <> iv ->
        Some (op, bound)
    | Ir.Reg bound, Ir.Reg rhs when rhs = iv && bound <> iv ->
        flip_comparison op |> Option.map (fun op -> (op, bound))
    | _ -> None
  in
  let loop_direction step inverse_op =
    if step > 0 && (inverse_op = Ast.Ge || inverse_op = Ast.Gt) then
      Some true
    else if step < 0 && (inverse_op = Ast.Le || inverse_op = Ast.Lt) then
      Some false
    else None
  in
  let find_initial_value header iv =
    let rec search index =
      if index < 0 then None
      else
        match instr_def cfg.Cfg.instrs.(index) with
        | Some dest when dest = iv -> (
            match cfg.Cfg.instrs.(index) with
            | Ir.Move (_, Ir.Imm value) -> Some value
            | _ -> None)
        | _ -> search (index - 1)
    in
    search (header - 1)
  in
  let candidate header latch =
    if latch - header < 3 then None
    else
      let body_size = latch - header - 2 in
      let iteration_body =
        Array.sub cfg.Cfg.instrs (header + 1) body_size |> Array.to_list
      in
      match
        ( cfg.Cfg.instrs.(header),
          List.rev iteration_body,
          cfg.Cfg.instrs.(latch - 1),
          cfg.Cfg.instrs.(latch) )
      with
      | ( Ir.Label header_label,
          update :: _,
          Ir.Binary (condition, comparison, lhs, rhs),
          Ir.BranchZero (Ir.Reg branch_condition, target) )
        when condition = branch_condition
             && target = header_label
             && body_size <= 20
             && List.for_all unrollable_loop_instr iteration_body -> (
          match linear_update update with
          | Some (iv, step)
            when step <> 0
                 && Option.value (IntMap.find_opt iv def_counts) ~default:0 = 2
                 &&
                 List.fold_left
                   (fun definitions instr ->
                     match instr_def instr with
                     | Some dest when dest = iv -> definitions + 1
                     | _ -> definitions)
                   0 iteration_body
                 = 1 -> (
              match normalize_comparison iv comparison lhs rhs with
              | Some (inverse_op, bound)
                when single_definition def_counts bound
                     &&
                     not
                       (List.exists
                          (fun instr -> instr_def instr = Some bound)
                          iteration_body) -> (
                  match loop_direction step inverse_op with
                  | Some ascending ->
                      let preferred_factor =
                        if body_size <= 10 then 8 else 4
                      in
                      let factor, expanded =
                        match
                          summarize_unrolled_body ~use_shift:false fresh_reg
                            preferred_factor iv iteration_body
                        with
                        | Some summarized -> (preferred_factor, summarized)
                        | None ->
                            let factor = if body_size <= 8 then 8 else 4 in
                            ( factor,
                              List.init factor (fun _ -> iteration_body)
                              |> List.concat )
                      in
                      let stride = Int64.abs (Int64.of_int step) in
                      let delta =
                        Int64.mul (Int64.of_int (factor - 1)) stride
                      in
                      if
                        delta <= 0L
                        || delta > Int64.of_int32 Int32.max_int
                      then None
                      else
                        let delta = Int64.to_int delta in
                        let safe_threshold =
                          if ascending then
                            Int64.add (Int64.of_int32 Int32.min_int)
                              (Int64.of_int delta)
                          else
                            Int64.sub (Int64.of_int32 Int32.max_int)
                              (Int64.of_int delta)
                        in
                        let safe_threshold = Int64.to_int safe_threshold in
                        let label_base =
                          ".L_dynamic_unroll" ^ header_label
                        in
                        let scalar_label =
                          fresh_label label_base "_scalar_tail"
                        in
                        let group_label =
                          fresh_label label_base "_grouped"
                        in
                        let done_label =
                          fresh_label label_base "_unroll_done"
                        in
                        let safe = fresh_reg () in
                        let limit = fresh_reg () in
                        let group_condition = fresh_reg () in
                        let tail_condition = fresh_reg () in
                        let safe_op = if ascending then Ast.Ge else Ast.Le in
                        let limit_op = if ascending then Ast.Sub else Ast.Add in
                        let statically_safe =
                          match find_initial_value header iv with
                          | Some initial when ascending ->
                              initial >= safe_threshold
                          | Some initial -> initial <= safe_threshold
                          | None -> false
                        in
                        let overflow_guard =
                          if statically_safe then []
                          else
                            [ Ir.Binary
                                ( safe,
                                  safe_op,
                                  Ir.Reg bound,
                                  Ir.Imm safe_threshold );
                              Ir.BranchZero (Ir.Reg safe, scalar_label) ]
                        in
                        Some
                          ( latch,
                            [ Ir.Label header_label ]
                            @ overflow_guard
                            @ [ Ir.Binary
                                ( limit,
                                  limit_op,
                                  Ir.Reg bound,
                                  Ir.Imm delta );
                              Ir.Binary
                                ( group_condition,
                                  inverse_op,
                                  Ir.Reg iv,
                                  Ir.Reg limit );
                              Ir.BranchZero
                                (Ir.Reg group_condition, group_label);
                              Ir.Jump scalar_label;
                              Ir.Label group_label ]
                            @ expanded
                            @ [ Ir.Binary
                                  ( group_condition,
                                    inverse_op,
                                    Ir.Reg iv,
                                    Ir.Reg limit );
                                Ir.BranchZero
                                  (Ir.Reg group_condition, group_label);
                                Ir.Binary
                                  ( tail_condition,
                                    inverse_op,
                                    Ir.Reg iv,
                                    Ir.Reg bound );
                                Ir.BranchZero
                                  (Ir.Reg tail_condition, scalar_label);
                                Ir.Jump done_label;
                                Ir.Label scalar_label ]
                            @ iteration_body
                            @ [ cfg.Cfg.instrs.(latch - 1);
                                Ir.BranchZero
                                  (Ir.Reg branch_condition, scalar_label);
                                Ir.Label done_label ] )
                  | None -> None)
              | _ -> None)
          | _ -> None)
      | _ -> None
  in
  let replacements =
    List.init count (fun index ->
        cfg.Cfg.succs.(index)
        |> List.filter_map (fun header ->
               if dominates doms header index then
                 match candidate header index with
                 | Some replacement -> Some (header, replacement)
                 | None -> None
               else None))
    |> List.concat
    |> List.fold_left
         (fun replacements (header, replacement) ->
           IntMap.add header replacement replacements)
         IntMap.empty
  in
  let rec rebuild index acc =
    if index >= count then List.rev acc
    else
      match IntMap.find_opt index replacements with
      | Some (latch, replacement) ->
          rebuild (latch + 1) (List.rev_append replacement acc)
      | None -> rebuild (index + 1) (cfg.Cfg.instrs.(index) :: acc)
  in
  rebuild 0 []

let materialize_loop_bound_once body =
  let cfg = Cfg.of_instrs body in
  let count = Array.length cfg.Cfg.instrs in
  let doms = dominators cfg in
  let backedges =
    List.init count (fun index ->
        cfg.Cfg.succs.(index)
        |> List.filter_map (fun succ ->
               if dominates doms succ index then Some (succ, index) else None))
    |> List.concat
  in
  let comparison_with_immediate = function
    | Ir.Binary (dest, (Ast.Lt | Ast.Gt | Ast.Le | Ast.Ge as op), lhs, Ir.Imm imm) ->
        Some (dest, op, lhs, imm, true)
    | Ir.Binary (dest, (Ast.Lt | Ast.Gt | Ast.Le | Ast.Ge as op), Ir.Imm imm, rhs) ->
        Some (dest, op, rhs, imm, false)
    | Ir.Binary (dest, (Ast.Eq | Ast.Ne as op), lhs, Ir.Imm imm) when imm <> 0 ->
        Some (dest, op, lhs, imm, true)
    | Ir.Binary (dest, (Ast.Eq | Ast.Ne as op), Ir.Imm imm, rhs) when imm <> 0 ->
        Some (dest, op, rhs, imm, false)
    | _ -> None
  in
  let candidate (header, latch) =
    if latch = 0 then None
    else
      match
        ( cfg.Cfg.instrs.(header),
          cfg.Cfg.instrs.(latch),
          comparison_with_immediate cfg.Cfg.instrs.(latch - 1) )
      with
      | ( Ir.Label _,
          Ir.BranchZero (Ir.Reg condition, _),
          Some (dest, op, operand, imm, immediate_on_rhs) )
        when condition = dest ->
          Some
            ( header,
              latch - 1,
              dest,
              op,
              operand,
              imm,
              immediate_on_rhs )
      | _ -> None
  in
  match List.find_map candidate backedges with
  | None -> body
  | Some
      ( header,
        comparison_index,
        dest,
        op,
        operand,
        imm,
        immediate_on_rhs ) ->
      let bound = max_reg_body body + 1 in
      cfg.Cfg.instrs
      |> Array.to_list
      |> List.mapi (fun index instr ->
             if index = header then [ Ir.Move (bound, Ir.Imm imm); instr ]
             else if index = comparison_index then
               if immediate_on_rhs then
                 [ Ir.Binary (dest, op, operand, Ir.Reg bound) ]
               else [ Ir.Binary (dest, op, Ir.Reg bound, operand) ]
             else [ instr ])
      |> List.concat

let materialize_loop_bounds body =
  let rec fix body =
    let next = materialize_loop_bound_once body in
    if next = body then body else fix next
  in
  fix body

let body_has_call body =
  List.exists
    (function
      | Ir.Call _ -> true
      | _ -> false)
    body

let inline_blocker = function
  | Ir.Call _ -> true
  | _ -> false

let inline_cost body =
  List.fold_left
    (fun cost -> function
      | Ir.LoadParam _ | Ir.Label _ | Ir.Return _ -> cost
      | _ -> cost + 1)
    0 body

let has_backedge body =
  let cfg = Cfg.of_instrs body in
  let doms = dominators cfg in
  cfg.Cfg.succs
  |> Array.to_list
  |> List.mapi (fun index succs -> (index, succs))
  |> List.exists (fun (index, succs) ->
         List.exists (fun succ -> dominates doms succ index) succs)

let inline_candidate (func : Ir.func) =
  func.Ir.name <> "main"
  && inline_cost func.Ir.body <= 40
  && not (List.exists inline_blocker func.Ir.body)
  && not (has_backedge func.Ir.body)

let build_inline_candidates funcs =
  List.fold_left
    (fun candidates func ->
      if inline_candidate func then StringMap.add func.Ir.name func candidates
      else candidates)
    StringMap.empty funcs

let subst_operand reg_values = function
  | Ir.Imm _ as imm -> imm
  | Ir.Reg reg -> (
      match IntMap.find_opt reg reg_values with
      | Some operand -> operand
      | None -> Diagnostic.fail "internal error: missing inline operand")

let inline_call next_reg fresh_label (callee : Ir.func) dest args =
  let fresh () =
    let reg = !next_reg in
    incr next_reg;
    reg
  in
  let reg_values =
    List.init (max_reg_body callee.Ir.body + 1) (fun reg -> (reg, Ir.Reg (fresh ())))
    |> List.fold_left
         (fun values (reg, operand) -> IntMap.add reg operand values)
         IntMap.empty
  in
  let subst_reg reg =
    match IntMap.find_opt reg reg_values with
    | Some (Ir.Reg mapped) -> mapped
    | _ -> Diagnostic.fail "internal error: missing inline register"
  in
  let label_values =
    List.fold_left
      (fun labels -> function
        | Ir.Label label -> StringMap.add label (fresh_label label) labels
        | _ -> labels)
      StringMap.empty callee.Ir.body
  in
  let subst_label label =
    match StringMap.find_opt label label_values with
    | Some mapped -> mapped
    | None -> Diagnostic.fail "internal error: missing inline label"
  in
  let continuation = fresh_label (".L_inline_" ^ callee.Ir.name ^ "_cont") in
  let lower = function
    | Ir.LoadParam (reg, index) ->
        [ Ir.Move (subst_reg reg, List.nth args index) ]
    | Ir.Move (reg, operand) ->
        [ Ir.Move (subst_reg reg, subst_operand reg_values operand) ]
    | Ir.Unary (reg, op, operand) ->
        [ Ir.Unary (subst_reg reg, op, subst_operand reg_values operand) ]
    | Ir.Binary (reg, op, lhs, rhs) ->
        [ Ir.Binary
            ( subst_reg reg,
              op,
              subst_operand reg_values lhs,
              subst_operand reg_values rhs ) ]
    | Ir.ShiftLeft (reg, operand, amount) ->
        [ Ir.ShiftLeft
            (subst_reg reg, subst_operand reg_values operand, amount) ]
    | Ir.LoadGlobal (reg, name) -> [ Ir.LoadGlobal (subst_reg reg, name) ]
    | Ir.StoreGlobal (name, operand) ->
        [ Ir.StoreGlobal (name, subst_operand reg_values operand) ]
    | Ir.Label label -> [ Ir.Label (subst_label label) ]
    | Ir.BranchZero (operand, label) ->
        [ Ir.BranchZero
            (subst_operand reg_values operand, subst_label label) ]
    | Ir.Jump label -> [ Ir.Jump (subst_label label) ]
    | Ir.Return operand ->
        let result =
          match dest with
          | None -> []
          | Some dest -> move_or_nop dest (subst_operand reg_values operand)
        in
        result @ [ Ir.Jump continuation ]
    | Ir.Call _ ->
        Diagnostic.fail "internal error: unsupported inline instruction"
  in
  List.concat_map lower callee.Ir.body @ [ Ir.Label continuation ]

let inline_func candidates (func : Ir.func) =
  let next_reg = ref (max_reg_body func.Ir.body + 1) in
  let used_labels = ref (labels_in_body func.Ir.body) in
  let label_counter = ref 0 in
  let rec fresh_label base =
    let candidate = Printf.sprintf "%s_inlined_%d" base !label_counter in
    incr label_counter;
    if StringSet.mem candidate !used_labels then fresh_label base
    else (
      used_labels := StringSet.add candidate !used_labels;
      candidate)
  in
  let rec loop acc = function
    | [] -> List.rev acc
    | Ir.Call (dest, name, args) :: rest when name <> func.Ir.name -> (
        match StringMap.find_opt name candidates with
        | Some callee ->
            let instrs = inline_call next_reg fresh_label callee dest args in
            loop (List.rev_append instrs acc) rest
        | None -> loop (Ir.Call (dest, name, args) :: acc) rest)
    | instr :: rest -> loop (instr :: acc) rest
  in
  { func with Ir.body = loop [] func.Ir.body }

let inline_round funcs =
  let candidates = build_inline_candidates funcs in
  funcs
  |> List.map (inline_func candidates)
  |> List.map (fun func -> { func with Ir.body = optimize_body func.Ir.body })

let rec inline_fix rounds funcs =
  if rounds = 0 then funcs
  else
    let next = inline_round funcs in
    if next = funcs then funcs else inline_fix (rounds - 1) next

let called_functions body =
  List.fold_left
    (fun calls -> function
      | Ir.Call (_, name, _) -> StringSet.add name calls
      | _ -> calls)
    StringSet.empty body

let remove_unreachable_funcs funcs =
  let funcs_by_name =
    List.fold_left
      (fun funcs_by_name (func : Ir.func) ->
        StringMap.add func.Ir.name func funcs_by_name)
      StringMap.empty funcs
  in
  let rec visit seen = function
    | [] -> seen
    | name :: rest ->
        if StringSet.mem name seen then visit seen rest
        else
          match StringMap.find_opt name funcs_by_name with
          | None -> visit seen rest
          | Some func ->
              let calls = called_functions func.Ir.body |> StringSet.elements in
              visit (StringSet.add name seen) (calls @ rest)
  in
  let reachable = visit StringSet.empty [ "main" ] in
  List.filter (fun (func : Ir.func) -> StringSet.mem func.Ir.name reachable) funcs

type param_fact =
  | ParamConst of int
  | ParamOverdef

let merge_param_fact current operand =
  match (current, operand) with
  | None, Ir.Imm value -> Some (ParamConst value)
  | Some (ParamConst current), Ir.Imm value when current = value ->
      Some (ParamConst current)
  | None, Ir.Reg _ | Some _, _ -> Some ParamOverdef

let constant_param_facts funcs =
  List.fold_left
    (fun facts (func : Ir.func) ->
      List.fold_left
        (fun facts -> function
          | Ir.Call (_, name, args) ->
              let current =
                StringMap.find_opt name facts |> Option.value ~default:IntMap.empty
              in
              let merged =
                args
                |> List.mapi (fun index operand -> (index, operand))
                |> List.fold_left
                     (fun params (index, operand) ->
                       IntMap.add index
                         (merge_param_fact (IntMap.find_opt index params) operand
                         |> Option.get)
                         params)
                     current
              in
              StringMap.add name merged facts
          | _ -> facts)
        facts func.Ir.body)
    StringMap.empty funcs

let specialize_constant_params facts (func : Ir.func) =
  match StringMap.find_opt func.Ir.name facts with
  | None -> func
  | Some params ->
      let body =
        List.map
          (function
            | Ir.LoadParam (dest, index) -> (
                match IntMap.find_opt index params with
                | Some (ParamConst value) -> Ir.Move (dest, Ir.Imm value)
                | Some ParamOverdef | None -> Ir.LoadParam (dest, index))
            | instr -> instr)
          func.Ir.body
      in
      { func with Ir.body = optimize_body body }

let propagate_constant_params rounds funcs =
  let rec fix rounds funcs =
    if rounds = 0 then funcs
    else
      let facts = constant_param_facts funcs in
      let next = List.map (specialize_constant_params facts) funcs in
      if next = funcs then funcs else fix (rounds - 1) next
  in
  fix rounds funcs

let split_params body =
  let rec loop params = function
    | Ir.LoadParam (dest, index) :: rest -> loop ((index, dest) :: params) rest
    | rest -> (List.sort compare params, rest)
  in
  loop [] body

let tail_loop_label name = ".L_" ^ name ^ "_tail_loop"

let rewrite_tail_recursion (func : Ir.func) =
  let params, rest = split_params func.Ir.body in
  if params = [] then func
  else
    let max_reg = max_reg_body func.Ir.body in
    let next_reg = ref (max_reg + 1) in
    let fresh () =
      let reg = !next_reg in
      incr next_reg;
      reg
    in
    let label = tail_loop_label func.Ir.name in
    let param_dests = List.map snd params in
    let rewrite_call args =
      if List.length args <> List.length param_dests then None
      else
        let temps = List.map (fun operand -> (fresh (), operand)) args in
        let save_args = List.map (fun (tmp, operand) -> Ir.Move (tmp, operand)) temps in
        let load_params =
          List.map2
            (fun param (tmp, _) -> Ir.Move (param, Ir.Reg tmp))
            param_dests temps
        in
        Some (save_args @ load_params @ [ Ir.Jump label ])
    in
    let rec rewrite acc = function
      | Ir.Call (Some ret, name, args) :: Ir.Return (Ir.Reg result) :: rest
        when name = func.Ir.name && ret = result -> (
          match rewrite_call args with
          | Some instrs -> rewrite (List.rev_append instrs acc) rest
          | None -> rewrite (Ir.Return (Ir.Reg result) :: Ir.Call (Some ret, name, args) :: acc) rest)
      | Ir.Call (None, name, args) :: Ir.Return operand :: rest when name = func.Ir.name -> (
          match rewrite_call args with
          | Some instrs -> rewrite (List.rev_append instrs acc) rest
          | None -> rewrite (Ir.Return operand :: Ir.Call (None, name, args) :: acc) rest)
      | instr :: rest -> rewrite (instr :: acc) rest
      | [] -> List.rev acc
    in
    let rewritten = rewrite [] rest in
    { func with Ir.body = List.map (fun (index, dest) -> Ir.LoadParam (dest, index)) params @ [ Ir.Label label ] @ rewritten }
let optimize_func func =
  let func = rewrite_tail_recursion func in
  let body = rotate_simple_loops_body func.Ir.body in
  { func with Ir.body = optimize_body body }

let run ~enabled (program : Ir.program) =
  if not enabled then program
  else
    let funcs =
      program.Ir.funcs
      |> List.map optimize_func
      |> remove_unreachable_funcs
      |> propagate_constant_params 4
      |> inline_fix 4
      |> remove_unreachable_funcs
      |> propagate_constant_params 4
      |> List.map (fun func ->
             let body =
               func.Ir.body
               |> close_linear_loops
               |> unroll_static_loops
               |> close_linear_loops
               |> unroll_dynamic_loops
               |> materialize_loop_immediates
             in
             let body =
               if body_has_call body then body else materialize_loop_bounds body
             in
             { func with Ir.body = body })
    in
    { program with Ir.funcs = funcs }
