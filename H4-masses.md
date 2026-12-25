# H4 — Les rapports de masses nécessaires à la minoration de volume

**CYRILUMI · 25 décembre 2026 · Résultat conditionnel**

Projet de Cyril Szymanski avec ChatGPT et Codex. Cette note poursuit le [calcul de H4 par mot](H4-volume.md) et la [réduction conditionnelle](REDUCTION-CONDITIONNELLE.md). Les définitions arithmétiques, la majoration des facteurs d’Euler, les estimations de Vandermonde et le calcul des indices proviennent de la preuve longue d’Alpöge et Claude, version `ab0b7522`.

## 1. Deux données suffisent pour cette étape

La note précédente utilisait une borne inférieure sur $\log X_u$ pour chaque mot $u$. Dans le modèle considéré, elle peut être déduite des deux conditions ci-dessous, pour tout $x$ suffisamment grand et tout indice de la famille. Les deux conditions sont à vérifier pour les mêmes données.

- Les [rapports de masses](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/StandardLattice.lean#L288-L290) sont requis sur les seuls entiers $M$ tels que $k<M\le r$, avec $r=k-1+m$ et $m\ge 2$. C’est la condition `MassBand`.
- La [minoration du volume total](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/StandardLattice.lean#L478-L483) est requise au rang $r$. C’est la condition `DstarLow`.

La condition `MassRatio₂` de la preuve longue porte sur tous les entiers $M\ge 3$. Ici, le nombre de rapports est $m-1$ **par modèle**. Les rangs peuvent varier avec le modèle et avec $x$. Ce résultat n’offre donc aucune borne fixe sur le nombre de rapports à vérifier pour l’ensemble des familles.

## 2. Pourquoi la première masse est strictement positive

Écrivons $a_M$ pour la masse au rang $M$. Sa [définition](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/HermitianLattices/StatementMass.lean#L11-L16) donne $a_M\ge0$. Avec les notations de la preuve longue, les [facteurs de transition](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/HermitianLattices/StatementMass.lean#L40-L42) valent

$$
R_M=\frac{\big((M-1)!\,(v/\pi)^M\big)^f}{\sqrt{(2v)^f}}
\,L_M.
$$

On utilise la positivité de $L_M$ et une borne sur son logarithme pour $M\ge3$. Le modèle impose $k\ge 2$, donc tous les rangs considérés satisfont cette restriction. Ces deux propriétés se déduisent du [calcul du produit d’Euler](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/GL3MeanSquares/HookFormulaTorsion/SumWeightsOverPrimeLeHalfDegree.lean#L377-L399) avec les données du corps considéré.

Supposons $a_M/a_{M-1}=R_M>0$ pour $k<M\le r$. Dans Lean, diviser par zéro donne zéro. Puisque $k+1\le r$, le premier rapport exclut $a_k=0$. Avec la non-négativité de la masse, cela donne $a_k>0$. De même, chaque dénominateur est non nul, ce qui justifie la multiplication par ce dénominateur. Pour chaque $k\le j\le r$,

$$
a_j=a_k\prod_{M=k+1}^{j}R_M>0.
$$

Si $r=k$, les conditions sur les rapports sont vides et $a_k=0$ est possible au niveau abstrait. Le fichier public [CyrilumiMasses.lean](CyrilumiMasses.lean) vérifie ce cas limite et le calcul sur l’intervalle non vide.

Ce raisonnement utilise la formule des rapports en hypothèse. Si la preuve de cette formule requiert elle-même la positivité, il faudra encore vérifier ce passage en amont.

## 3. Retour à la borne par mot

La preuve longue établit des [bornes d’indices](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/ThickPlacesCorollaryOfAnyTranslate.lean#L105-L135) en comptant les matrices admissibles. Le calcul des [positions libres](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/ThickPlacesCorollaryOfAnyTranslate.lean#L171-L305), avec le [dénombrement par blocs](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/GL3MeanSquares/HookFormulaTorsion/HilbertSchmidtHalfBound.lean#L497-L547) et les cardinaux des groupes linéaires, permet de retrouver la condition `Conclusion4a` pour chaque modèle. Cette condition intervient dans le calcul et ne figure plus parmi les hypothèses que la famille doit fournir.

On reprend alors le calcul de [weylLaw_lower_eventually](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/ThickPlacesCorollaryOfAnyTranslate.lean#L1968-L2007). Les modifications portent sur les entrées de ce calcul.

1. Le produit fini ci-dessus donne la comparaison entre les masses aux deux rangs, avec leur positivité.
2. La dernière clause de `PartFourSectionBData` suffit à cet endroit. On l’utilise directement sous la forme
   $$
   (2/3)^f a_r I_{\rm sig}\prod_\rho\dim V(\lambda_\rho)\le D_\star.
   $$
3. Les paramètres et les tailles de la famille donnent [DataB aux poids réalisés](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1085-L1096). Le calcul passe par la minoration de Vandermonde [pour un seul mot](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LogVandermondeBounds/LogRatioLowerBound.lean#L26-L45). La comparaison des déterminants de deux mots n’est pas demandée.

Pour $0<\varepsilon<1/52$, on obtient ainsi la borne `VolumeLower`. Le passage au quantificateur « pour tout $\varepsilon$ suffisamment petit » s’effectue en restreignant le seuil admissible à $\min(\varepsilon_0,1/104)$. Les constantes de la minoration peuvent dépendre de la famille, et restent uniformes en $x$, pour tous les indices et tous les mots.

## 4. Ce qui reste à établir

Dans `rh_of_mass`, le champ `lower` du [résultat précédent](H4-volume.md) est remplacé par le champ `mass`, qui réunit les deux conditions de la section 1. Les quinze autres champs restent présents, tout comme `contextOne`, `DesignExists` et les hypothèses sur les constantes. Les deux conditions de masse et de volume n’ont pas été établies ici sur toutes les familles. L’implication reste conditionnelle.

Le calcul publié ne revendique aucune nouveauté pour le télescopage des produits, le dénombrement des matrices ou la loi de Weyl. L’apport étudié est la délimitation des hypothèses utilisées à cet endroit de la voie CYRILUMI.

## 5. Comment vérifier le calcul

Le fichier [CyrilumiMasses.lean](CyrilumiMasses.lean) contient le calcul algébrique indépendant du modèle. Dans un environnement Lean 4.33.1 où Mathlib est disponible, exécuter depuis le répertoire du fichier

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiMasses.olean CyrilumiMasses.lean
leanchecker --verbose CyrilumiMasses
```

Dans la version de travail, `mass_band_product` applique ce raisonnement directement dans le modèle. Voici les conditions exactes de la réduction.

```lean
def MassBand (D : D7) : Prop :=
  ∀ M : ℕ, D.R.k < M → M ≤ D.R.r → massI D M / massI D (M - 1) = ratioH D M

def MassInputs {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, MassBand (Fm.D x i) ∧ DstarLow (Fm.D x i)
```

[AuditMasse.lean](AuditMasse.lean) et le [journal de contrôle](CONTROLE-MASSES.md) suivent les dépendances depuis `rh_of_mass`. Le premier parcours suit les preuves sur 26 modules locaux. Le second examine aussi les types et les modules chargés sous les préfixes `Formalism`, `Development` et `ReciprocityTheory`. Il rencontre `MassBand` et `DstarLow`. Il ne rencontre ni `MassRatio₂` ni `PartFourSectionBData` dans ce périmètre.

La compilation et la relecture par `leanchecker` portent sur les modules de preuve ajoutés. Le relevé des axiomes de `rh_of_mass` donne `propext`, `Classical.choice` et `Quot.sound`. L’audit requiert les modules de travail et les adaptations locales de la preuve longue. Les quatre fichiers publics décrivent cette expérience et permettent de rejouer séparément le calcul algébrique. Ils ne permettent pas à eux seuls de reconstruire la réduction complète.
