import CyrilumiCotes
import Lean.Util.FoldConsts

/-!
CYRILUMI · Vérification interne des dépendances du calcul sur les côtés
Cyril Szymanski avec ChatGPT et Codex. Parcours des corps et des types,
à partir de fixed_of_sides. Le second parcours part du lemme séparé
side_five. Le contrôle s'arrête aux bibliothèques externes.
-/
open Lean Meta
open Cyrilumi.Cotes Formalism.L2.Indef
namespace Cyrilumi.AuditCotes

private partial def traceProject (env : Environment) (mods : List Name)
    (todo : List Name) (seen : NameSet := {}) : NameSet := Id.run do
  match todo with
  | [] => return seen
  | n :: ns =>
    if seen.contains n then return traceProject env mods ns seen
    let seen := seen.insert n
    if let some i := env.getModuleIdxFor? n then
      let md := env.header.moduleNames[i.toNat]!
      if mods.contains md || (`Cyrilumi).isPrefixOf n || (md.toString.startsWith "Cyrilumi") || (`Formalism).isPrefixOf md || (`Development).isPrefixOf md ||
          (`ReciprocityTheory).isPrefixOf md then
        if let some info := env.find? n then
          let more := info.type.getUsedConstants.toList ++ ns
          if let some value := info.value? (allowOpaque := true) then
            return traceProject env mods (value.getUsedConstants.toList ++ more) seen
          return traceProject env mods more seen
    return traceProject env mods ns seen


set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let mods := [`TrancheBase1,`TrancheBase2,`TrancheBase3,`TrancheBase4,`TrancheBase5,
    `TrancheBase6,`TrancheBase7,`CoteComplet,`AmontGa,`CyrilumiCinq,`CyrilumiCotes]
  let needed := [``Formalism.DivisorInequality.slope_bounds,
    ``Formalism.DivisionValues.gram_determinant_quotient_metric,
    ``Formalism.DivisionValues.spectral_determinant_formula,
    ``Formalism.DivisionValues.lattice_gluing,
    ``Formalism.EigenvalueLevelCeiling.ramified_basic_bound,
    ``IndefSide.boundsMu]
  for root in [``fixed_of_sides, ``Cyrilumi.AmontBase.side_five] do
    logInfo m!"Départ {root}"
    let seen := traceProject env mods [root]
    for name in needed do
      unless seen.contains name do throwError m!"Dépendance manquante {name}"
      logInfo m!"Présent {name}"
    for name in [``IndefExtra.fun0, ``IndefCore.fun1, ``IndefCore, ``IndefData.FUN] do
      if seen.contains name then throwError m!"Appel à examiner {name}"
      logInfo m!"Absent du parcours {name}"
    if root == ``fixed_of_sides then
      for name in [``SidePoint,``SixPieces,``BasePlaces.dual_le,``passage_from_places,
          ``Cyrilumi.AmontBase.side_passage,``Cyrilumi.Blocs.positive_target,
          ``Cyrilumi.Blocs.passage_joint,``Cyrilumi.Blocs.combine_losses,
          ``Cyrilumi.Portee.price_of_passage] do
        unless seen.contains name do throwError m!"Dépendance manquante {name}"
        logInfo m!"Présent {name}"
      for name in [``grid_of_total,``limit_from_places,``Cyrilumi.AmontBase.side_five] do
        if seen.contains name then throwError m!"Appel à examiner {name}"
        logInfo m!"Absent du parcours {name}"

#print axioms fixed_of_sides
#print axioms Cyrilumi.AmontBase.side_five
end Cyrilumi.AuditCotes
