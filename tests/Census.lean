import Lean
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := args.toArray.map String.toName
  unless roots.size == 145 do throw <| IO.userError "missing modules"
  withImportModules (roots.map fun m => {module := m}) {} fun env => do
    let mut entries : Std.HashMap Name (Name × ConstantInfo) := {}
    let mut raw := 0
    for m in env.header.moduleNames, md in env.header.moduleData do
      if roots.contains m then
        for n in md.constNames, ci in md.constants do
          raw := raw + 1
          if let some (first,old) := entries[n]? then
            let same := old.levelParams == ci.levelParams && old.type == ci.type && old.value? true == ci.value? true
            IO.println s!"repeated name {n} in {m}, first in {first}, same level parameters, type and value {same}"
            unless same do throw <| IO.userError "conflicting duplicate"
          entries := entries.insert n (m,ci)
    unless raw == 1946 && entries.size == 1942 do throw <| IO.userError "unexpected totals"
    IO.println s!"PASS {raw} stored entries, {entries.size} distinct local names"
