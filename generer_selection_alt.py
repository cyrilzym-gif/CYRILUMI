"""CYRILUMI · Raccord à la construction arithmétique, 26 décembre 2026.

Cyril Szymanski avec ChatGPT et Codex. Génère une adaptation locale de la
formalisation Alpöge et Claude, révision ab0b7522. Les portions reprises
restent attribuées à leur source. Ne modifie pas les fichiers de référence.
Le résultat est un candidat à compiler, pas une preuve certifiée par ce script.
"""
from pathlib import Path
import argparse
import hashlib

SERIES = "Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries."
BOXES = "Development.AutomorphicArithmetic.CharacterBoxes."
CHECKS = {
    SERIES + "TopShape": "9647d4cbe444f79de90c7a5371801e83c58a040499bf03fd61faf37be9e6eaa3",
    SERIES + "TopPlug": "7d1d7972a4abe1284c5e4da9dd65a6eb605b06efb5e993b298fe5aaed88e9adf",
    SERIES + "SiegelEisensteinSecondTermHypotheses": "e761e876e3236895eec1b67b5a2118846ddfcc6883eed367ac6cc78523da15f2",
    SERIES + "EveryCharacterOfLiteratureOfVWin": "246b74eeb03dae250c45b46c155b3590cb53c2bac86f5e35f4b74338db487068",
    BOXES + "MainConclusion": "a5f71e107087e37b2c598709795b0f56c0a6741cf1e8ab99ee1f97e2fce0fe34",
    SERIES + "HefunFunTop": "c185f8cf2c52a6d7a11d3e4d751b79c6f417fa1a751472bf3ae74442b5cc60b3",
}

def replace_one(s, target, replacement):
    if s.count(target) != 1:
        raise ValueError("Ancrage absent ou ambigu — " + target)
    return s.replace(target, replacement)

def render(read):
    sources = {}
    for key, expected in CHECKS.items():
        s = read(key).replace('\r\n', '\n')
        if hashlib.sha256(s.encode()).hexdigest() != expected:
            raise ValueError("Source différente de la révision contrôlée — " + key)
        sources[key.split(".")[-1]] = s.splitlines()

    def lines(src, first, last):
        return "\n".join(sources[src][first-1:last])

    # TopShape est repris jusqu'à la production de hE, juste avant topDesWin.
    shape = lines("TopShape", 31, 51)
    shape = replace_one(shape, "UpperTheory.Top.shape_closed_link_n_of_green",
                        "UpperTheory.Top.cyrilumi_shape")
    shape = replace_one(shape, "UpperTheory.Top.TopG", "UpperTheory.Top.CyrilumiGoal")
    shape = replace_one(shape, "maxHeartbeats 2000000", "maxHeartbeats 8000000")
    goal = """namespace UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.HC GlobalTheory.EX

abbrev CyrilumiMass : FamClass := fun Fm =>
  flipTwoThree.fam0 Fm StandardLattice.MassRatio₂ ∧
  flipTwoThree.fam0 Fm StandardLattice.BaseVolumeEqualsMass

def CyrilumiGoal : Prop :=
  ∀ (la : ℝ) (G : FReq), 1 < la → HostExW la G.req →
    (∀ {eps : ℝ} (Fm : FamP eps), G.cls la Fm → HypV Fm.toFamCore) →
    Cyrilumi.Selection.Selected (fun Fm => G.cls la Fm ∧ CyrilumiMass Fm)

def CyrilumiAll : Prop :=
  ∀ ψ : PChar, Cyrilumi.Selection.Selected
    (fun Fm => (GChi ψ).cls (3 / 2) Fm ∧ CyrilumiMass Fm)
end UpperTheory.Top"""

    attach = """  haveI : Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram := ⟨GlobalTheory.hermRepUnram⟩
  have p := Formalism.MainNotions.Wire.famGLmin_of_realPlaceSecondLayer (D3 3 𝒜) tie hU hG
  have cnt : Closed (D3 3 𝒜) (fun Fm _ => CountF Fm) :=
    (p.h2b.and (p.h2v.and p.h3)).imp fun Fm _ _ h =>
      countF_fam Fm (family_part_five_of_explicit_constants Fm
        (StandardLattice.division_level_prime_family Fm h.1 h.2.1 h.2.2))
  have sharp := _root_.Formalism.L2.DIV.FunSharpTop.closed_funSharp_alt
    𝒜 sel selS selP selDH selC selB hRB hPA hDivG rRows
  exact Cyrilumi.Selection.retain
    (WithTw (WithSm (WithChN fun Fm => 𝒜 Fm ∧ G.cls la Fm))) (D3 3 𝒜)
    (G.cls la) UpperTheory.Top.CyrilumiMass hE
    (fun Fm H hc ch tu dg => ⟨hsub Fm hc,⟨H,ch⟩,tu,dg⟩)
    (fun _ hc => hc.1.1.1.2)
    (fun Fm he hc => UpperTheory.Top.divinN_of_hypV Fm he (hV Fm hc))
    nRest (_root_.GlobalTheory.Top.closed_linkEta_of_duty 𝒜 sel hduty)
    (_root_.GlobalTheory.Top.Irr.closed_linkIRR_of_join_count hGreen 𝒜 sel cIc hcI irrC)
    (_root_.GlobalTheory.Top.link_alt_alt_alt 𝒜 sel selS selP selDH selC selB hPA hLamP hDivG zL)
    hDIV hgl.1
    (_root_.GlobalTheory.Top.link_alt_alt_bis 𝒜 sel selS hWu hRF hTF c30 hc30 sTy sNG sM sLp sO h30 hInstR)
    cnt sharp (p.h2b.and p.h2v)
end"""

    # TopPlug, 12–15. Le but porte sur les témoins arithmétiques.
    plug = lines("TopPlug", 11, 13)
    plug = replace_one(plug, "zero_free_all_of_green_v_win", "cyrilumi_of_green")
    plug = replace_one(plug, "Formalism.HC.ZeroFreeAll :=", "UpperTheory.Top.CyrilumiAll := by")
    plug += """
  obtain ⟨data⟩ := h
  have keep : UpperTheory.Top.CyrilumiGoal :=
    _root_.GlobalTheory.Fc.forall_goal_of_shape_of_hyps _ _ _ _
      (UpperTheory.Top.cyrilumi_shape hG) trivial trivial data
  intro ψ
  exact keep (3/2) (UpperTheory.Top.GChi ψ) (by norm_num)
    (UpperTheory.Top.supplyChi ψ (hV ψ)) (UpperTheory.Top.hypV_of_cls ψ (3/2))
end"""
    layer = lines("SiegelEisensteinSecondTermHypotheses", 41, 43) + "\n"
    layer += lines("SiegelEisensteinSecondTermHypotheses", 69, 74)
    layer = replace_one(layer, "every_character_of_theta_integrals_local_matching", "cyrilumi_of_theta")
    layer = replace_one(layer, "UpperTheory.EveryCharacter", "UpperTheory.Top.CyrilumiAll")
    layer = replace_one(layer, "every_character_of_green_v_win", "cyrilumi_of_green")

    lit = lines("EveryCharacterOfLiteratureOfVWin", 810, 813)
    lit = replace_one(lit, "every_character_of_literature_of_vWin", "cyrilumi_of_literature")
    lit = replace_one(lit, "every_character_of_theta_integrals_local_matching", "cyrilumi_of_theta")
    lit = replace_one(lit, "UpperTheory.EveryCharacter", "UpperTheory.Top.CyrilumiAll")

    end = lines("MainConclusion", 7, 11)
    end = end.replace("UpperTheory.FinalTheorems.everyCharacter", "UpperTheory.FinalTheorems.cyrilumi_all")
    end = end.replace("UpperTheory.EveryCharacter", "UpperTheory.Top.CyrilumiAll")
    end = replace_one(end, "every_character_of_literature_of_vWin", "cyrilumi_of_literature")
    start = """import CyrilumiConservation
import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.HefunFunTop
import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.TopPlug
""" + lines("MainConclusion", 1, 4)
    start += """

/-!
CYRILUMI · Adaptation de la formalisation Alpöge et Claude, ab0b7522.
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Sources adaptées dans ThirdPlaceSeries et CharacterBoxes.
Candidat à compiler dans l'arbre de référence complet.
-/
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 8000000
noncomputable section"""
    tail = """open Formalism.BasicNotions Formalism.HC

theorem Cyrilumi.Selection.trivialCharacter :
    Cyrilumi.Selection.Selected
      (fun Fm => (UpperTheory.Top.GChi PChar.one).cls (3/2) Fm ∧ UpperTheory.Top.CyrilumiMass Fm) :=
  UpperTheory.FinalTheorems.cyrilumi_all PChar.one

#print axioms Cyrilumi.Selection.trivialCharacter
end"""
    return "\n\n".join([start,goal,"section\n"+shape+"\n"+attach,"section\n"+plug,
                        "section\n"+layer+"\nend",lit,end,tail]) + "\n"

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('racine', type=Path, help='Répertoire contenant Development et Formalism')
    parser.add_argument('sortie', type=Path, help='Nouveau fichier Lean à créer')
    args = parser.parse_args()
    def read_module(key):
        return (args.racine / (key.replace(".", "/") + ".lean")).read_text(encoding="utf-8-sig")
    res = render(read_module)
    with args.sortie.open("x", encoding="utf-8", newline="\n") as out:
        out.write(res)
    print(hashlib.sha256(res.encode()).hexdigest(), args.sortie)

