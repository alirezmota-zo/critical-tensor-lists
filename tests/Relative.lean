import Lean
import Lean.Replay
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let previous := (args.take 14).toArray.map String.toName
  let added := (args.drop 14).toArray.map String.toName
  unless previous.size == 14 && added.size == 145 do throw <| IO.userError "bad input"
  withImportModules (previous.map fun n => {module := n}) {} fun base => do
    unless base.header.moduleNames.size == 18552 do throw <| IO.userError "extra imports"
    for m in added do
      if base.header.moduleNames.contains m then throw <| IO.userError s!"base included {m}"
    IO.println s!"base {previous.size} modules plus imports, none of the {added.size} added modules"
    withImportModules ((previous ++ added).map fun n => {module := n}) {} fun data => do
      let mut cs : Std.HashMap Name ConstantInfo := {}
      for m in data.header.moduleNames, md in data.header.moduleData do
        if added.contains m then
          for n in md.constNames do
            if (base.find? n).isSome then throw <| IO.userError s!"already imported: {n}"
            let some ci := data.find? n | throw <| IO.userError s!"no input: {n}"
            if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"nonlogical {n}"
            if let .axiomInfo _ := ci then throw <| IO.userError s!"new axiom {n}"
            cs := cs.insert n ci
      unless cs.size == 1942 do throw <| IO.userError s!"unexpected number of declarations {cs.size}"
      let mut boundary : NameSet := {}
      for (_,ci) in cs do
        for d in ci.getUsedConstantsAsSet do
          if !cs.contains d then
            unless (base.find? d).isSome do throw <| IO.userError s!"unaccounted external reference {d}"
            boundary := boundary.insert d
      let fout ← IO.FS.Handle.mk "Relative-names.txt" .writeNew
      for (n,_) in cs do fout.putStrLn (toString n)
      fout.flush
      IO.println s!"{cs.size} new declarations absent from base. All {boundary.toList.length} direct external dependencies present."
      (← IO.getStdout).flush
      let checked ← base.toKernelEnv.replay cs
      for (n,_) in cs do
        unless (checked.find? n).isSome do throw <| IO.userError s!"unchecked {n}"
      IO.println "PASS all local declarations replayed over pinned external libraries"
