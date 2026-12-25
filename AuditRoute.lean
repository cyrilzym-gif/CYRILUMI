import CyrilumiGeometrie
import Lean.Util.FoldConsts

/- Contrôle du chemin reliant le calcul centré aux zéros, sous l'hypothèse
d'existence des familles. Les dépendances extérieures restent chargées. -/
open Lean Meta
open Formalism.MainNotions.Lnk
open UpperTheory.Comparison₂
open Cyrilumi.BudgetFinal Cyrilumi.PhaseV
namespace Cyrilumi.AuditRoute

private partial def traceUses (env : Environment) (mods : List Name)
    (todo : List Name) (seen : NameSet := {}) : NameSet := Id.run do
  match todo with
  | [] => return seen
  | n :: ns =>
    if seen.contains n then return traceUses env mods ns seen
    let seen := seen.insert n
    if let some i := env.getModuleIdxFor? n then
      if mods.contains env.header.moduleNames[i.toNat]! then
        if let some info := env.find? n then
          if let some value := info.value? (allowOpaque := true) then
            return traceUses env mods (value.getUsedConstants.toList ++ ns) seen
    return traceUses env mods ns seen

run_cmd do
  let env ← getEnv
  let mods := [`CyrilumiGeometrie,`CyrilumiDescente,`Agregat,`Masse,`Contributions,`Pentes,`Niveaux,`Construction,`Recours,`BudgetFinal,`CyrilumiConcentration,`Conclusion, `RelaisFamille, `Aval, `Landau, `CyrilumiEcarts,
     `CyrilumiRecentrage, `CyrilumiPonctuel, `CyrilumiRaccord, `CyrilumiQuotient,
     `CyrilumiBudget, `CyrilumiCap, `PhaseVFlat, `PhaseVArithmetic, `PhaseVRecord,
     `PhaseVModel, `PhaseVWindow, `PhaseVNormalize, `PhaseVResults]
  for mod in mods do
    unless env.header.moduleNames.contains mod do throwError m!"Missing module {mod}"
  let uses := traceUses env mods [``rh_of_route]
  for name in [``rh_of_aggregate,``aggregate_from_route,``Formalism.MainNotions.StandardLattice.aggregate_via_route,``Formalism.MainNotions.StandardLattice.volume_via_route,``Cyrilumi.Descente.descend,``Cyrilumi.Descente.combine,``rh_of_volume,``volume_of_aggregate,``Formalism.MainNotions.StandardLattice.lower_from_aggregate,``Formalism.MainNotions.StandardLattice.adjusted_log,``Formalism.MainNotions.StandardLattice.massK_word,``Formalism.MainNotions.StandardLattice.levelRowCard_holds,
    ``Formalism.HermitianLattices.GenusMassVolumes.log_l_value_field_bound,``Formalism.HermitianLattices.GenusMassVolumes.index_ratio_bound,``Formalism.LogVandermondeBounds.vandermonde_place_lower_bound,
    ``Formalism.MainNotions.GlobalTheoryTheory.JDB.dataB_fam,``rh_of_design,``rh_of_prior,``pair_of_lower,``pair_lower_at,``slopes_from_upper,``slopes_field,``rh_of_families,``families_of_design,``linkCoreBudget,``model_budget_each,``latPieces,``rankPieces,``matKPieces,``linkMuPieces,``UpperTheory.Top.divinN_of_hypV,``overD_eq_quotientCost,``floor_frame,``low_sum_eq_quotient,
    ``model_tail_m7,``record_tail,``ramified_tail,``flat_tail,``Formalism.HN.frame_centered_tail,
    ``Formalism.HN.TheoremFWithTail,``Cyrilumi.Tail.clipped_mean,``arithmetic_inputs,``centered_window,
    ``Cyrilumi.Translates.each_with_budget,``Cyrilumi.Translates.budget_iff,``UpperTheory.Comparison₂.zeroFreeOn_of_chainTied,
    ``UpperTheory.Comparison₂.tiedCore_of_chainTied,``UpperTheory.Comparison₂.core_gm_cyr,
    ``Deduction.ch_top_cyr,``Deduction.ch_core,``Formalism.riemannHypothesis_of_zero_free_halfPlane] do
    unless uses.contains name do throwError m!"Missing dependency {name}"
    logInfo m!"Uses {name}"
  for name in [``Formalism.MainNotions.StandardLattice.oneStep_of_second,``rh_of_mass,``Formalism.MainNotions.StandardLattice.mass_band_product,``Formalism.MainNotions.StandardLattice.aggregate_of_band,``quotient_zero_of_fifth, ``moyenne_of_majorant, ``full_cost_old,
      ``linkCoreCyrilumi,``linkCoreMoyen,``model_full_each,``Formalism.MainNotions.Lnk.latF,``Formalism.MainNotions.Lnk.rrRankF_of,``Formalism.MainNotions.Lnk.matKF_of,``Formalism.MainNotions.J.linkMu_of_linkDIV, ``model_centered_m7, ``record_comparison, ``model_quotient_assembly,
      ``Formalism.MainNotions.Lnk.Mod.data_HHBound,
      ``Formalism.MainNotions.Lnk.Mod.data_HComp, ``Formalism.MainNotions.Lnk.Mod.data_Count5,
      ``Formalism.HN.TheoremFSharpRational, ``Cyrilumi.centered_m7] do
    if uses.contains name then throwError m!"Unexpected call {name}"
    logInfo m!"No call along audited paths to {name}"

private partial def traceProject (env : Environment) (mods : List Name)
    (todo : List Name) (seen : NameSet := {}) : NameSet := Id.run do
  match todo with
  | [] => return seen
  | n :: ns =>
    if seen.contains n then return traceProject env mods ns seen
    let seen := seen.insert n
    if let some i := env.getModuleIdxFor? n then
      let md := env.header.moduleNames[i.toNat]!
      if mods.contains md || (`Formalism).isPrefixOf md || (`Development).isPrefixOf md ||
          (`ReciprocityTheory).isPrefixOf md then
        if let some info := env.find? n then
          let more := info.type.getUsedConstants.toList ++ ns
          if let some value := info.value? (allowOpaque := true) then
            return traceProject env mods (value.getUsedConstants.toList ++ more) seen
          return traceProject env mods more seen
    return traceProject env mods ns seen

set_option maxHeartbeats 15000000 in
run_cmd do
  let env ← getEnv
  let mods := [`CyrilumiGeometrie,`CyrilumiDescente,`Agregat,`Masse,`Contributions,`Pentes,`Niveaux,`Construction,`Recours,`BudgetFinal,`CyrilumiConcentration,`Conclusion, `RelaisFamille, `Aval, `Landau, `CyrilumiEcarts,
     `CyrilumiRecentrage, `CyrilumiPonctuel, `CyrilumiRaccord, `CyrilumiQuotient,
     `CyrilumiBudget, `CyrilumiCap, `PhaseVFlat, `PhaseVArithmetic, `PhaseVRecord,
     `PhaseVModel, `PhaseVWindow, `PhaseVNormalize, `PhaseVResults]
  let seen := traceProject env mods [``rh_of_route]
  for name in [``Formalism.MainNotions.StandardLattice.Conclusion2,``Formalism.MainNotions.StandardLattice.MassBand,``Formalism.MainNotions.StandardLattice.DstarLow,``Formalism.MainNotions.StandardLattice.MassRatio₂,``Formalism.MainNotions.StandardLattice.PartFourSectionBData,
    ``Formalism.MainNotions.StandardLattice.VandermondeVariationBound,
    ``Formalism.MainNotions.StandardLattice.PartFiveFamilyBounds,``Formalism.MainNotions.LinkDIV,``Formalism.MainNotions.LinkDIV_at,
    ``Formalism.MainNotions.Lnk.CountF,``Formalism.MainNotions.Lnk.Count_at,
    ``Formalism.MainNotions.Lnk.Mod.data_HComp,``Formalism.MainNotions.Lnk.Mod.data_HHBound,
    ``Formalism.MainNotions.Lnk.Mod.data_Count5,``Formalism.MainNotions.ChainTied,
    ``Formalism.HN.TheoremFSharpRational,``Formalism.MainNotions.Lnk.moyenne_of_majorant,
    ``Cyrilumi.PhaseV.full_cost_old,``Cyrilumi.PhaseV.record_comparison] do
    if seen.contains name then
      logInfo m!"Reached in project traversal {name}"
    else logInfo m!"Outside project traversal {name}"
  for name in [``Formalism.MainNotions.StandardLattice.RouteInput,``Formalism.MainNotions.StandardLattice.Aggregate,``Formalism.MainNotions.StandardLattice.referenceMass,``Formalism.MainNotions.StandardLattice.scaleError,``VolumeLower,``Formalism.MainNotions.flipTwoThree.LevelUpper,``DivisionBudget,``LevelPairFCyrilumi,``Formalism.MainNotions.DesignExists,
    ``Cyrilumi.PhaseV.quotientCost,``Cyrilumi.PhaseV.frameMean, ``Formalism.HN.TheoremFWithTail] do
    unless seen.contains name do throwError m!"Missing project dependency {name}"
    logInfo m!"Reached in project traversal {name}"
#check rh_of_route
#print axioms rh_of_route
#check rh_of_aggregate
#print axioms rh_of_aggregate
#check rh_of_volume
#print axioms rh_of_volume
#check rh_of_design
#print axioms rh_of_design
#check rh_of_families
#print axioms rh_of_families
end Cyrilumi.AuditRoute