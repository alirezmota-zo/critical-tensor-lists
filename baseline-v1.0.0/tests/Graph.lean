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
    let modf ← IO.FS.Handle.mk "Modules.tsv" .writeNew
    let edge ← IO.FS.Handle.mk "Graph.tsv" .writeNew
    for m in mods, md in env.header.moduleData do
      modf.putStrLn s!"{m}\t{md.constants.size}\t{String.intercalate "\t" (md.imports.toList.map fun i => toString i.module)}"
      if roots.contains m then
        todo := todo ++ md.constNames
    modf.flush
    IO.println s!"imported modules {mods.size}, local constants {todo.size}"
    let mut cs : Std.HashMap Name ConstantInfo := {}
    let mut skip := 0
    let mut th := 0
    let mut localTh := 0
    let mut count := 0
    let mut edges := 0
    let mut modules : NameSet := {}
    let out ← IO.FS.Handle.mk "Local.tsv" .writeNew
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
      modules := modules.insert m
      if roots.contains m then
        count := count+1
        out.putStrLn s!"{n}\t{m}"
      if let .thmInfo _ := ci then
        th := th+1
        if roots.contains m then localTh := localTh+1
      if let .axiomInfo _ := ci then
        IO.println s!"AXIOM {m} {n}"
      let mut deps := ci.getUsedConstantsAsSet.toList
      if let .inductInfo info := ci then deps := info.all ++ deps
      edges := edges+deps.length
      edge.putStrLn s!"{n}\t{m}\t{String.intercalate "\t" (deps.map toString)}"
      for d in deps do
        if !cs.contains d then todo := todo.push d
    edge.flush
    out.flush
    IO.println s!"{count} project entries {localTh} local theorems {th} total theorems {modules.toList.length} modules {edges} dependencies"
    unless count == 1942 && cs.size == 174820 && edges == 8427734 do throw <| IO.userError "unexpected size"
    IO.println s!"closure {cs.size}, skipped {skip}"
    if skip != 0 then throw <| IO.userError "incomplete closure"
    if cs.isEmpty then throw <| IO.userError "no roots"
    (← IO.getStdout).flush
