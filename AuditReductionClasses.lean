import ReductionClasses
import Lean.Util.FoldConsts

/- Contrôle du chemin reliant le calcul centré aux zéros, sous l'hypothèse
d'existence des familles. Les dépendances extérieures restent chargées. -/
open Lean Meta
open Formalism.MainNotions.Lnk
open UpperTheory.Comparison₂
open Cyrilumi.CreditFinal Cyrilumi.PhaseV
namespace Cyrilumi.AuditReductionClasses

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

set_option maxHeartbeats 35000000 in
run_cmd do
  let env ← getEnv
  let mods := [`ReductionClasses,`H4Demi,`PisteNiveau,`TrancheBase1,`TrancheBase2,`TrancheBase3,`TrancheBase4,`TrancheBase5,`TrancheBase6,`TrancheBase7,`CoteComplet,`Mesures,`Pentes,`Niveaux,`DivisionFixe,`CyrilumiJauges,`CyrilumiOrigine,`CyrilumiSept,`CyrilumiHauteurs,`CyrilumiPortee,`AmontGa,`DivisionLocale,`RaccordMots,`CyrilumiLiaison,`CyrilumiMots,`CyrilumiProfils,`Construction,`Recours,`ReductionCredit,`ModeleCredit,`CyrilumiQuotientHN,`Conclusion, `RelaisFamille, `Aval, `Landau, `CyrilumiEcarts,
     `CyrilumiRecentrage, `CyrilumiPonctuel, `CyrilumiRaccord, `CyrilumiQuotient,
     `CyrilumiBudget, `CyrilumiCap, `PhaseVFlat, `PhaseVArithmetic, `PhaseVRecord,
     `PhaseVModel, `PhaseVWindow, `PhaseVNormalize, `PhaseVResults]
  let seen := traceProject env mods [``rh_of_classes]
  logInfo m!"OrbitMaps imported: {env.contains `Cyrilumi.Cotes.OrbitMaps}"
  for name in [``Cyrilumi.Blocs.orbit_credit,`Cyrilumi.Cotes.OrbitMaps,``Cyrilumi.Blocs.index_credit,``Cyrilumi.Blocs.almost_constant,``Cyrilumi.Cotes.SideMaps,``Formalism.DivisorInequality.slope_bounds,``Formalism.L2.Indef.IndefSide.boundsMu,``Formalism.L2.Indef.IndefExtra.fun0,``Formalism.L2.Indef.IndefData.FUN,``Formalism.L2.Indef.IndefCore,``Formalism.MainNotions.LinkDIV,``Formalism.MainNotions.LinkDIV_at,
    ``Formalism.MainNotions.Lnk.CountF,``Formalism.MainNotions.Lnk.Count_at,
    ``Formalism.MainNotions.Lnk.Mod.data_HComp,``Formalism.MainNotions.Lnk.Mod.data_HHBound,
    ``Formalism.MainNotions.Lnk.Mod.data_Count5,``Formalism.MainNotions.ChainTied,
    ``Formalism.HN.TheoremFSharpRational,``Formalism.MainNotions.Lnk.moyenne_of_majorant,
    ``Cyrilumi.PhaseV.frameMean, ``Cyrilumi.PhaseV.full_cost_old,``Cyrilumi.PhaseV.record_comparison] do
    if seen.contains name then
      logInfo m!"Reached in project traversal {name}"
    else logInfo m!"Outside project traversal {name}"
  for name in [``Cyrilumi.Cotes.fixed_of_classes,``Cyrilumi.Cotes.BasePlaces.dual_direct,``Cyrilumi.Cotes.ClassMaps,``Cyrilumi.Blocs.class_credit,``Cyrilumi.Blocs.passage_class,``Cyrilumi.Cotes.ClassPoint,``Formalism.L2.Indef.IndefRows.stepB,``pair_of_half,``Formalism.MainNotions.StandardLattice.aggregate_via_negative,``Formalism.MainNotions.StandardLattice.HalfInput,``rh_of_fixed,``DivisionCredit,``LevelPairFCyrilumi,``FixedDivision,``Cyrilumi.Portee.SourceBound,``Cyrilumi.Paliers.StepCheck,
    ``Cyrilumi.QuotientHN.quotientCost,``Cyrilumi.PhaseV.creditAt, ``Formalism.HN.TheoremFWithTail] do
    unless seen.contains name do throwError m!"Missing project dependency {name}"
    logInfo m!"Reached in project traversal {name}"
#print axioms rh_of_classes
end Cyrilumi.AuditReductionClasses
