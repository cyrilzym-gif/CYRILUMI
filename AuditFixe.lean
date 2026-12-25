import DivisionFixe
import Lean.Util.FoldConsts

/- Contrôle du chemin reliant le calcul centré aux zéros, sous l'hypothèse
d'existence des familles. Les dépendances extérieures restent chargées. -/
open Lean Meta
open Formalism.MainNotions.Lnk
open UpperTheory.Comparison₂
open Cyrilumi.CreditFinal Cyrilumi.PhaseV
namespace Cyrilumi.AuditFixe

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
  let mods := [`DivisionFixe,`CyrilumiJauges,`CyrilumiOrigine,`CyrilumiSept,`CyrilumiHauteurs,`CyrilumiPortee,`AmontGa,`DivisionLocale,`RaccordMots,`CyrilumiLiaison,`CyrilumiMots,`CyrilumiProfils,`Construction,`Recours,`ReductionCredit,`ModeleCredit,`CyrilumiQuotientHN,`Conclusion, `RelaisFamille, `Aval, `Landau, `CyrilumiEcarts,
     `CyrilumiRecentrage, `CyrilumiPonctuel, `CyrilumiRaccord, `CyrilumiQuotient,
     `CyrilumiBudget, `CyrilumiCap, `PhaseVFlat, `PhaseVArithmetic, `PhaseVRecord,
     `PhaseVModel, `PhaseVWindow, `PhaseVNormalize, `PhaseVResults]
  for mod in mods do
    unless env.header.moduleNames.contains mod do throwError m!"Missing module {mod}"
  let uses := traceUses env mods [``rh_of_fixed]
  for name in [``rh_of_families,``rh_of_steps,``steps_of_fixed,``steps_iff,``Cyrilumi.Blocs.ordinary_of_passage,
    ``Cyrilumi.Portee.uniform_test,``Cyrilumi.Portee.source_of_family,``Cyrilumi.Portee.source_of_gauges,
    ``Cyrilumi.Portee.source_bound,``Cyrilumi.Portee.error_bound,``Cyrilumi.Portee.rank_cost,
    ``Cyrilumi.Portee.step_of_source,``Cyrilumi.Portee.gauges_of_family,
    ``Formalism.MainNotions.DIV.HookProducts.Row4.ga_pow,
    ``Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.fo_pow,
    ``Formalism.MainNotions.DIV.Proofs.hExpl6_lower_pow,
    ``Cyrilumi.Paliers.step_check_iff,``Cyrilumi.Paliers.two_minima,``linkCoreCredit,``model_credit_each,``Cyrilumi.QuotientHN.overD_eq_quotientCost,``Cyrilumi.QuotientHN.low_sum_eq_quotient,
    ``model_price_m7,``model_credit_m7,``record_tail,``ramified_tail,``flat_tail,``Formalism.HN.frame_centered_tail,
    ``Formalism.HN.TheoremFWithTail,``Cyrilumi.Tail.clipped_mean,``arithmetic_inputs,``centered_window,
    ``UpperTheory.Comparison₂.zeroFreeOn_of_chainTied,
    ``UpperTheory.Comparison₂.tiedCore_of_chainTied,``UpperTheory.Comparison₂.core_gm_cyr,
    ``Deduction.ch_top_cyr,``Deduction.ch_core,``Formalism.riemannHypothesis_of_zero_free_halfPlane] do
    unless uses.contains name do throwError m!"Missing dependency {name}"
    logInfo m!"Uses {name}"
  for name in [``of_points,``point_to_step,``floor_frame,``model_tail_m7,``quotient_zero_of_fifth, ``moyenne_of_majorant, ``full_cost_old,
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
  let mods := [`DivisionFixe,`CyrilumiJauges,`CyrilumiOrigine,`CyrilumiSept,`CyrilumiHauteurs,`CyrilumiPortee,`AmontGa,`DivisionLocale,`RaccordMots,`CyrilumiLiaison,`CyrilumiMots,`CyrilumiProfils,`Construction,`Recours,`ReductionCredit,`ModeleCredit,`CyrilumiQuotientHN,`Conclusion, `RelaisFamille, `Aval, `Landau, `CyrilumiEcarts,
     `CyrilumiRecentrage, `CyrilumiPonctuel, `CyrilumiRaccord, `CyrilumiQuotient,
     `CyrilumiBudget, `CyrilumiCap, `PhaseVFlat, `PhaseVArithmetic, `PhaseVRecord,
     `PhaseVModel, `PhaseVWindow, `PhaseVNormalize, `PhaseVResults]
  let seen := traceProject env mods [``rh_of_fixed]
  for name in [``Formalism.MainNotions.LinkDIV,``Formalism.MainNotions.LinkDIV_at,
    ``Formalism.MainNotions.Lnk.CountF,``Formalism.MainNotions.Lnk.Count_at,
    ``Formalism.MainNotions.Lnk.Mod.data_HComp,``Formalism.MainNotions.Lnk.Mod.data_HHBound,
    ``Formalism.MainNotions.Lnk.Mod.data_Count5,``Formalism.MainNotions.ChainTied,
    ``Formalism.HN.TheoremFSharpRational,``Formalism.MainNotions.Lnk.moyenne_of_majorant,
    ``Cyrilumi.PhaseV.frameMean, ``Cyrilumi.PhaseV.full_cost_old,``Cyrilumi.PhaseV.record_comparison] do
    if seen.contains name then
      logInfo m!"Reached in project traversal {name}"
    else logInfo m!"Outside project traversal {name}"
  for name in [``DivisionCredit,``LevelPairFCyrilumi,``FixedDivision,``Cyrilumi.Portee.SourceBound,``Cyrilumi.Paliers.StepCheck,
    ``Cyrilumi.QuotientHN.quotientCost,``Cyrilumi.PhaseV.creditAt, ``Formalism.HN.TheoremFWithTail] do
    unless seen.contains name do throwError m!"Missing project dependency {name}"
    logInfo m!"Reached in project traversal {name}"
#check rh_of_fixed
#print axioms rh_of_fixed
#check rh_of_steps
#print axioms rh_of_steps
#check steps_of_fixed
#check steps_iff
end Cyrilumi.AuditFixe
