import CyrilumiFamilleLignes
import Lean.Util.FoldConsts

/- Contrôle du chemin reliant le calcul centré aux zéros, sous l'hypothèse
d'existence des familles. Les dépendances extérieures restent chargées. -/
open Lean Meta
open Formalism.MainNotions.Lnk
open UpperTheory.Comparison₂
open Cyrilumi.BudgetFinal Cyrilumi.PhaseV
namespace Cyrilumi.AuditLignes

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
  let mods := [`CyrilumiFamilleLignes,`CyrilumiLignes,`CyrilumiRecollement,`CyrilumiSeparation,`CyrilumiCombinaisons,`CyrilumiColonnes,`CyrilumiPrix,`CyrilumiNiveauxGrille,`CyrilumiRemontee,`CyrilumiGrille,`CyrilumiPassage,
    `CyrilumiVariation,`CyrilumiBase,`CyrilumiTests,`CyrilumiAires,`CyrilumiImage,`CyrilumiPrimal,
    `CyrilumiQuotientHN,`CyrilumiRealisation,`CyrilumiReserve,`CyrilumiDegres,`Mesures,`Orthogonalite,`EcartDegre,`CyrilumiGeometrie,`CyrilumiDescente,`Agregat,`Masse,`Contributions,`Pentes,`Niveaux,`Construction,`Recours,`BudgetFinal,`CyrilumiConcentration,`Conclusion, `RelaisFamille, `Aval, `Landau, `CyrilumiEcarts,
     `CyrilumiRecentrage, `CyrilumiPonctuel, `CyrilumiRaccord, `CyrilumiQuotient,
     `CyrilumiBudget, `CyrilumiCap, `PhaseVFlat, `PhaseVArithmetic, `PhaseVRecord,
     `PhaseVModel, `PhaseVWindow, `PhaseVNormalize, `PhaseVResults]
  for mod in mods do
    unless env.header.moduleNames.contains mod do throwError m!"Missing module {mod}"
  let uses := traceUses env mods [``rh_of_rows]
  for name in [``rows_to_remaining,``division_of_rows,``Cyrilumi.Passage.rows_bound,
      ``Cyrilumi.Passage.rows_envelope,``Cyrilumi.Passage.rows_signed,
      ``Cyrilumi.Passage.sandwich,``Cyrilumi.Variation.two_sided,
      ``Cyrilumi.Blocs.rows_total,``Cyrilumi.Blocs.separate,``Cyrilumi.Blocs.descend,
      ``Cyrilumi.Blocs.height_simple,``Cyrilumi.Passage.height_column,
      ``Cyrilumi.QuotientHN.transport_span,``Cyrilumi.QuotientHN.step_span_rank,
      ``Cyrilumi.QuotientHN.image_step,
      ``Cyrilumi.QuotientHN.quotientCost_primal,``Cyrilumi.QuotientHN.base_via_tests,
      ``Cyrilumi.QuotientHN.count_from_tests,``Cyrilumi.QuotientHN.kappa_count,
      ``path_before,``stable,``final_from_path,``rh_of_route,``rh_of_aggregate,
      ``rh_of_volume,``rh_of_design,``rh_of_families,``linkCoreBudget,``model_budget_each,
      ``Cyrilumi.Translates.each_with_budget,``UpperTheory.Comparison₂.zeroFreeOn_of_chainTied,
      ``Formalism.riemannHypothesis_of_zero_free_halfPlane] do
    unless uses.contains name do throwError m!"Missing proof {name}"
    logInfo m!"Used in proof {name}"
  for name in [``rh_of_before,``division_before,``Cyrilumi.Passage.four_mean,``Cyrilumi.Passage.five_budget,
      ``Cyrilumi.Passage.rows_grid_cap,``Cyrilumi.Passage.test_envelope,
      ``Cyrilumi.QuotientHN.cost_from_maps,``Cyrilumi.Passage.signed_from_other,``Cyrilumi.Passage.clean_zero,
      ``Cyrilumi.Passage.grid_clean,``Cyrilumi.Passage.optimal,
      ``Cyrilumi.QuotientHN.base_zero,``Cyrilumi.PhaseV.full_cost_old,
      ``Cyrilumi.QuotientHN.quotient_zero_of_fifth,``Cyrilumi.PhaseV.quotient_zero_of_fifth] do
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
          (`ReciprocityTheory).isPrefixOf md || (`PI).isPrefixOf md then
        if let some info := env.find? n then
          let more := info.type.getUsedConstants.toList ++ ns
          if let some value := info.value? (allowOpaque := true) then
            return traceProject env mods (value.getUsedConstants.toList ++ more) seen
          return traceProject env mods more seen
    return traceProject env mods ns seen

set_option maxHeartbeats 60000000 in
run_cmd do
  let env ← getEnv
  let mods := [`CyrilumiFamilleLignes,`CyrilumiLignes,`CyrilumiRecollement,`CyrilumiSeparation,`CyrilumiCombinaisons,`CyrilumiColonnes,`CyrilumiPrix,`CyrilumiNiveauxGrille,`CyrilumiRemontee,`CyrilumiGrille,`CyrilumiPassage,
    `CyrilumiVariation,`CyrilumiBase,`CyrilumiTests,`CyrilumiAires,`CyrilumiImage,`CyrilumiPrimal,
    `CyrilumiQuotientHN,`CyrilumiRealisation,`CyrilumiReserve,`CyrilumiDegres,`Mesures,`Orthogonalite,`EcartDegre,`CyrilumiGeometrie,`CyrilumiDescente,`Agregat,`Masse,`Contributions,`Pentes,`Niveaux,`Construction,`Recours,`BudgetFinal,`CyrilumiConcentration,`Conclusion, `RelaisFamille, `Aval, `Landau, `CyrilumiEcarts,
     `CyrilumiRecentrage, `CyrilumiPonctuel, `CyrilumiRaccord, `CyrilumiQuotient,
     `CyrilumiBudget, `CyrilumiCap, `PhaseVFlat, `PhaseVArithmetic, `PhaseVRecord,
     `PhaseVModel, `PhaseVWindow, `PhaseVNormalize, `PhaseVResults]
  let seen := traceProject env mods [``rh_of_rows]
  for name in [``RowsBudget,``Available,``Cyrilumi.Blocs.Rows,``Formalism.IndefR.LatticeTransfer.core_of,
      ``Formalism.IndefR.LatticeTransfer.metric,``Formalism.IndefR.LatticeTransfer.idemE,
      ``Formalism.IndefR.LatticeTransfer.idemP_of,``Cyrilumi.Passage.OfferedRows,``Cyrilumi.Passage.envelope,
      ``Cyrilumi.Passage.Adapts,``Cyrilumi.Variation.share,``DivisionBudget,
      ``Formalism.L2.Theta.DsigHC,``Formalism.MainNotions.RT.MassRatioUnderVolume,
      ``Formalism.MainNotions.RT.GenusMassUnderVolume] do
    unless seen.contains name do throwError m!"Missing in traversal {name}"
    logInfo m!"Reached in project traversal {name}"
  for name in [``Formalism.MainNotions.LinkDIV,``Formalism.MainNotions.LinkDIV_at,
      ``Cyrilumi.Passage.HasGrid,``BeforeBudget,``Cyrilumi.Passage.clean] do
    logInfo m!"Present in project traversal {name} = {seen.contains name}"
#check rh_of_rows
#print axioms rh_of_rows
#check Cyrilumi.Passage.optimal
#print axioms Cyrilumi.Passage.optimal
end Cyrilumi.AuditLignes
