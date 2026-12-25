import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
CYRILUMI · Relecture locale d'une suite de modules avec Lean 4.33.1
Cyril Szymanski avec ChatGPT et Codex. Utilise Lean.Replay selon le
principe de LeanChecker (Kim Morrison et Sebastian Ullrich, Lean 4,
Apache 2.0). La base initiale réunit les imports extérieurs aux modules
nommés en ligne de commande. Les modules doivent être non scindés,
sans axiome déclaré, et fournis dans l'ordre des dépendances.
Une équation auxiliaire produite deux fois par Lean ne peut être retenue
qu'avec le même type, les mêmes univers et le même corps de théorème.
Le contrôle n'est pas une reconstruction des imports extérieurs.
-/
open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := args.map String.toName
  if names.isEmpty || names.eraseDups.length != names.length then
    throw <| IO.userError "liste vide ou module répété"
  let mut modules : Array (Name × ModuleData) := #[]
  let mut base : Array Import := #[]
  for n in names do
    let path ← findOLean n
    IO.println s!"Lecture de {n}"
    let rest := OLeanLevel.server.adjustFileName path
    if ← rest.pathExists then throw <| IO.userError "module scindé"
    let parts ← readModuleDataParts #[path]
    let some (md, _) := parts[0]? | throw <| IO.userError "module vide"
    modules := modules.push (n, md)
    for i in md.imports do
      if !names.contains i.module && !base.contains i then base := base.push i
  let (_, state) ← importModulesCore base |>.run
  let mut env ← finalizeImport state base {} 0 false false (isModule := true)
  for n in names do
    if env.header.moduleNames.contains n then throw <| IO.userError s!"collision {n}"
  IO.println s!"Socle extérieur, {env.header.moduleNames.size} modules. Aucun module cible déjà chargé."
  for (n,md) in modules do
    for i in md.imports do
      if names.contains i.module && !(names.takeWhile (· != n)).contains i.module then
        throw <| IO.userError s!"ordre incorrect pour {n}"
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut skip := 0
    let mut duplicates := 0
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then skip := skip+1
      if (env.toKernelEnv.find? ci.name).isSome then
        IO.println s!"Nom déjà présent dans le socle ou un module antérieur, {ci.name}"
        unless (ci.name.toString.endsWith ".eq_1") && (`Cyrilumi.Cotes.BasePlaces).isPrefixOf ci.name do
          throw <| IO.userError s!"doublon {ci.name}"
        let some (.thmInfo a) := env.toKernelEnv.find? ci.name
          | throw <| IO.userError "ancien nom autre qu'un théorème"
        let .thmInfo b := ci | throw <| IO.userError "nouveau nom autre qu'un théorème"
        unless a.levelParams == b.levelParams && a.type == b.type && a.value == b.value do
          throw <| IO.userError s!"équations différentes {ci.name}"
        IO.println s!"Même déclaration auxiliaire, univers, type et preuve identiques pour {ci.name}"
        duplicates := duplicates + 1
      if let .axiomInfo _ := ci then throw <| IO.userError s!"axiome {ci.name}"
      batch := batch.insert ci.name ci
    env ← env.replay batch
    IO.println s!"OK {n} | déclarations soumises {batch.size} | noms déjà présents {duplicates} | non sûres ou partielles écartées {skip}"
    (← IO.getStdout).flush
  IO.println s!"Relecture terminée pour {names.length} modules."
