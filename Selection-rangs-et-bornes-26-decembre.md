# Une même sélection pour le rang, la géométrie et le budget

Cyril Szymanski, avec ChatGPT et Codex · CYRILUMI · 26 décembre 2026

**Résultat de l’étape 29.** Le cadre de Hida se déduit des paramètres de toute famille déjà constituée au sens de FamP, à partir d’un seuil commun à tous les indices et à tous les mots. Dans la construction commune, on peut donc retirer l’hypothèse séparée sur les poids et, sous les deux conditions arithmétiques précisées ci-dessous, celle sur le rang positif.

## 1. La condition de poids

Pour une famille fixée, la positivité de $\varepsilon$ donne finalement $x\le\exp(x^{\varepsilon/3})$. Notons $B$ et $B'$ les deux échelles réelles du paramétrage. Les estimations de taille donnent alors $24x\le B'\le B$. La croissance des deux facteurs de niveau et la congruence de norme donnent $B^2\le T$. Les bornes sur les entrées des poids permettent ainsi de vérifier l’inégalité $4a_{\max}<T$, la condition d’alcôve et le signe des poids supérieurs. Avec $2 f N_m+1<T$, cela donne le cadre de Hida.

Le théorème cadre_direct de Rang29Direct établit cette conclusion pour tous les indices et tous les mots au-delà du même seuil. Il n’exige pas TuSize. Cette dernière condition intervient encore ailleurs dans la construction globale.

## 2. Le rang et sa perte

Deux entrées restent nécessaires dans cette voie.

- La condition de sélection ChosenProviso avec constante strictement positive assure que la dimension initiale $n$ est positive. Au stade LargeClass, on l’extrait de ChosenE.
- La conclusion familiale de niveau, notée H10 ici et nommée product_first_zeroth_parts.ConclusionOnFamily dans les sources, fournit la formule de dimension une fois le cadre de Hida vérifié. Cette conclusion demeure une hypothèse.

Avec $T$ le premier associé au mot et $f$ le nombre de conditions de norme, on obtient pour chaque mot un entier $b\ge1$ vérifiant

$$
n=(T-1)^f b,\qquad r=(T-2)^f b\ge63^f.
$$

L’entier b est commun aux deux dimensions du mot. Il peut varier avec le mot ou l’indice. Écrivons $d$ pour la dimension de l’image de l’application réunissant les normes locales restreintes à l’espace initial. On a $r+d=n$. La perte vérifie la borne entière

$$
4 k^{31}d\le n.
$$

En effet, l’inégalité de Bernoulli donne $(T-1)d\le f n$, tandis que les paramètres assurent $4k^{31} f\le T-1$. On peut aussi obtenir la même borne sans la formule en prouvant $(T-1)\dim\operatorname{im}N_v\le n$ pour chaque place. La positivité seule découle également d’une période non nulle pour le mot, si l’on sait en produire une.

## 3. Ce que les théorèmes réunissent

Le théorème simultane29 combine ChosenProviso de constante 3, H10 et les données de lignes Lignes29 sur une seule sélection. Il associe à chaque indice les rangs de tous les mots, les compatibilités géométriques, la borne $9\delta B^6\le1$, le paquet de division et les données du passage complexe. Le calibrage entier utilise un seul indice de référence par abscisse. Pour une majoration commune S des coefficients de coût, le seuil supplémentaire $x\ge\exp(S/\mathrm{budget28}(M))$ suffit à absorber ces coefficients.

Les conditions géométriques de la [note sur les rangs](Rangs-et-geometrie-26-decembre.md) sont les propriétés internes CxData.H3 et CxData.H4. Les hypothèses globales H3, H4 et H9 font aussi intervenir la division, les pentes et le comptage. Le théorème familles29 réutilise la même sélection pour LinkN, ModelsOn, DIVinN, BridgeRowsF et Primitives. Il conserve les hypothèses externes de sélection, de masse, de comptage, de comparaison numérique, de calibrage et de croissance.

**Ce qui reste ouvert.** Il faut notamment réaliser les colonnes et les identifications intégrales sur les réseaux de référence, vérifier les matrices de Gram et de périodes, établir les conditions de passage complexe, identifier le profil numérique et les poids de la récurrence, puis majorer les trois contributions locales. Ces poids de récurrence diffèrent des poids du cadre de Hida. La construction reste conditionnelle. Elle ne démontre pas l’hypothèse de Riemann.

## 4. Contrôles et extrait de preuve

Lean 4.33.1 a vérifié onze modules locaux et un noyau autonome. Les 65 interrogations d’axiomes sur les déclarations contrôlées ne font apparaître que propext, Classical.choice et Quot.sound. Les vérifications locales emploient des parties des sources amont d’Alpöge et Claude, révision ab0b7522. Le résultat muRank_of_chosen dans JointsL donne déjà une voie conditionnelle vers la positivité. Le travail de cette étape précise les conditions de poids, la factorisation entière et la perte de rang.

Le noyau autonome compile avec les trois imports de référence indiqués ci-dessous. Les deux essais du raccord complet à HypsAlt s’arrêtent avant l’examen des preuves, aux imports de Hyps et de RecBridge. L’extrait suivant montre l’identification du noyau et le calcul de dimension.

```lean
import Formalism.SharpRestriction.ParConsts
import Formalism.LocalRingCardinality.Lemmas
import Formalism.SharpRestriction.GlobalTheoremInputs
noncomputable section
namespace Cyrilumi.Reference29
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HC
open NumberField Module IsDedekindDomain
set_option maxHeartbeats 32000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
variable (D : D7) (u : D.what₂.Word)
abbrev A := (D.mem u).A

def traceLocale (v : (A D u).vT) := ((A D u).Nm v).domRestrict (A D u).Mu0
def joint := LinearMap.pi fun v => (traceLocale D u v).rangeRestrict
def defaut := finrank ℂ (LinearMap.range (joint D u))

theorem noyau :
    (LinearMap.ker (joint D u)).map (A D u).Mu0.subtype = (A D u).Mram := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨y.property,?_⟩
    change (A D u).Mu0.subtype y ∈ (⨅ v, ((A D u).Nm v).ker)
    rw [Submodule.mem_iInf]
    intro v
    change joint D u y = 0 at hy
    rw [LinearMap.mem_ker]
    exact congrArg Subtype.val (congrFun hy v)
  · rintro ⟨hy,hz⟩
    refine ⟨⟨z,hy⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    funext v
    change z ∈ (⨅ v, ((A D u).Nm v).ker) at hz
    rw [Submodule.mem_iInf] at hz
    exact Subtype.ext (LinearMap.mem_ker.mp (hz v))

theorem dimension : defaut D u + (A D u).du = D.duS u := by
  let _ := (A D u).Mu0_fd
  have he := (LinearEquiv.ofInjective ((A D u).Mu0.subtype.comp (LinearMap.ker (joint D u)).subtype)
    ((A D u).Mu0.subtype_injective.comp (LinearMap.ker (joint D u)).subtype_injective)).finrank_eq
  rw [LinearMap.range_comp,Submodule.range_subtype,noyau] at he
  change defaut D u + finrank ℂ (A D u).Mram = finrank ℂ (A D u).Mu0
  rw [← he]
  exact LinearMap.finrank_range_add_finrank_ker _

#print axioms dimension
end Cyrilumi.Reference29
end
```

[Étape sur les périodes et le budget](Periodes-et-bornes-26-decembre.md)
