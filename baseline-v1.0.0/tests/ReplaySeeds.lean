import Lean
import Lean.Replay
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := args.toArray.map String.toName
  if roots.isEmpty then throw <| IO.userError "empty source list"
  withImportModules (roots.map fun m => {module := m}) {} fun env => do
    let mods := env.header.moduleNames
    let mut todo : Array Name := #[]
    let want ← IO.FS.lines "Seeds.txt"
    let wm ← IO.FS.lines "SeedMods.txt"
    let s := Std.HashSet.ofList want.toList
    let ms := Std.HashSet.ofList wm.toList
    for m in mods, md in env.header.moduleData do
      if ms.contains (toString m) then
        for n in md.constNames do
          if s.contains (toString n) && !(todo.contains n) then todo := todo.push n
    IO.println s!"Calculated {todo.size} roots"
    unless want.size > 0 && todo.size == want.size do throw <| IO.userError "invalid seeds"
    let edge ← IO.FS.Handle.mk "Empty-names.txt" .writeNew
    let mut cs : Std.HashMap Name ConstantInfo := {}
    let mut skip := 0
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if cs.contains n then continue
      let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
      let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"unattributed {n}"
      let m := mods[idx.toNat]!
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"UNSAFE OR PARTIAL {m} {n}"
        skip := skip + 1
        continue
      cs := cs.insert n ci
      if let .axiomInfo _ := ci then
        IO.println s!"AXIOM {m} {n}"
      let mut deps := ci.getUsedConstantsAsSet.toList
      if let .inductInfo info := ci then deps := info.all ++ deps
      edge.putStrLn (toString n)
      for d in deps do
        if !cs.contains d then todo := todo.push d
    edge.flush
    IO.println s!"closure {cs.size}, skipped {skip}"
    if skip != 0 then throw <| IO.userError "incomplete closure"
    if cs.isEmpty then throw <| IO.userError "no roots"
    (← IO.getStdout).flush
    let empty ← mkEmptyEnvironment 0
    let checked ← empty.toKernelEnv.replay cs
    for (n,_) in cs do
      unless (checked.find? n).isSome do throw <| IO.userError s!"unchecked {n}"
    IO.println s!"CLOSURE REPLAY PASS {cs.size} entries in an initially empty kernel environment"
