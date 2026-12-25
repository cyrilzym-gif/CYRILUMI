# H4 — Degrés exacts et marge admissible sur les volumes

**CYRILUMI · 25 décembre 2026 · Réduction conditionnelle**

Cyril Szymanski avec ChatGPT et Codex. Cette note poursuit la [descente sur les signatures](H4-descente.md). Elle utilise les définitions et les résultats de la [preuve longue d’Alpöge et Claude, version ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522).

## 1. Le résultat en une formule

Supposons que pour chaque place $\rho$ le degré formel soit exactement la dimension attendue,

$$
d_\sigma(\rho)=\dim V(\lambda_\rho).
$$

On peut alors tolérer, dans chacune des $m$ comparaisons de volumes, un même facteur multiplicatif

$$
F=\left(\frac32\right)^{f/m}\ge\frac32
$$

**sans augmenter la constante d’erreur** dans la minoration par mot. Les $m$ comparaisons comprennent le départ au rang $k$ et les $m-1$ passages de rang jusqu’à $r=k-1+m$. Ici $f$ désigne le nombre de places du modèle et $2\le m\le f$.

Pour le voir, posons $A=a_k\prod_{i=k+1}^{r}R_i$ comme dans la [note précédente](H4-descente.md). Au départ, on demande $a_k\le F V(Y)$ pour tout espace admissible de signature $(k,0)$. Pour chaque autre rang $i$ de la descente et chaque espace admissible $Y$ de la signature choisie, il faut un prédécesseur $Z$ tel que

$$
V(Z)R_i\le F V(Y).
$$

Les $m$ facteurs donnent ensemble $A\le F^m V(Y_0)$, où $Y_0$ est l’espace initial au rang $r$. La minoration utilisée en aval demande

$$
\left(\frac23\right)^f A I_\sigma \prod_\rho\dim V(\lambda_\rho)
\le V(Y_0) I_\sigma \prod_\rho d_\sigma(\rho).
$$

Elle suit de l’égalité des degrés et de $(2/3)^f F^m=1$. Le paramètre de perte supplémentaire $B$ peut être choisi égal à zéro dans la descente.

À titre d’exemple, si $m=4$ et $f=8$, chaque comparaison dispose d’un facteur $9/4$. Le modèle numérique où les quatre pertes atteignent simultanément leur maximum épuise exactement la marge. Ce calcul ne donne aucune information sur la réalisation arithmétique d’un tel cas.

### Portée de la borne

Pour des pertes logarithmiques signées $b,e_{k+1},\dots,e_r$, la condition suffisante est

$$
b+\sum_{i=k+1}^r e_i \le f\log(3/2).
$$

La valeur de $\log F$ est maximale pour un plafond commun déduit de cette seule somme lorsque toutes les pertes peuvent saturer le plafond simultanément. Des compensations peuvent autoriser des pertes individuelles supérieures. La condition n’est pas présentée comme nécessaire à l’hypothèse de Riemann.

Le module [CyrilumiReserve.lean](CyrilumiReserve.lean) vérifie la somme, le partage uniforme, le facteur minimal et la limite du partage uniforme. Ce module n’importe que Mathlib.

## 2. Deux façons d’obtenir les degrés exacts

### A. Conserver la valeur fixée lors de la construction

Le prédicat [DsigHC](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/BesselHermitianTheta/DefsReal.lean#L28-L34) identifie le degré à la valeur de Harish-Chandra pour le paramètre de la ligne. Le lemme [dimV_eq_fdegHC](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/StandardLattice.lean#L320-L327) donne l’égalité avec la dimension pour un paramètre strictement décroissant. Le changement d’indexation préserve cette dimension.

L’identité ainsi utilisée apparaît déjà dans la [définition de trueDsig](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Definitions/Foundations/CdScaleTieIff.lean#L79) et dans le [témoin de construction](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DsigEq.lean#L47-L55). La preuve de travail part de l’identité une fois celle-ci disponible sur le modèle. Le transport depuis toutes les classes de la construction demeure à vérifier dans le projet complet.

### B. Rétablir la valeur à partir d’un écart suffisant

Le [lien entre le degré et les représentations](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalRingCardinality/DataTies.lean#L17-L21) identifie la valeur quand une représentation appropriée a été fournie. Il ne garantit pas à lui seul son existence.

Pour la signature $(p,q)$, avec $p,q\ge1$ et $r=p+q$, on retient le seuil suffisant

$$
h=32rpq+3.
$$

Il est strictement supérieur à $\max(2r,8r\min(p,q))$ et à $32rpq+2$. Cela permet de satisfaire les conditions numériques des deux entrées externes suivantes.

- L’[existence d’une série discrète à grand écart](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/HarishChandraMultiplicityBound.lean#L16-L21) fournit la représentation.
- La [formule du degré à grand écart](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalDegreeGap/HCFdegRGap.lean#L9-L19) fournit sa valeur dans la normalisation fixée. La [preuve correspondante](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalDegreeGap/HCFdegRGapHolds.lean#L108-L111) appartient au projet amont.

Dans les paramètres de la famille, l’écart disponible est au moins $r^{19} f^5 L/C_0$, avec $L=x^\varepsilon$ et $C_0=\max(5,\mathrm{CYL}+1)$. Dès que $L\ge35C_0$, cette quantité dépasse ou atteint $35r^3$, qui majore $h$. Pour tout $\varepsilon>0$, le seuil en $x$ est donc commun à tous les indices de la famille. Le calcul utilise les [données de taille de la famille](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1085-L1096) et le [calcul d’écart de la preuve longue](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/ThickPlacesCorollaryOfAnyTranslate.lean#L511-L536).

Le module local reprend la [preuve d’orthogonalité](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSchur.lean#L626-L629) et la [conversion à la mesure normalisée](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FormalDegreeGap/DimensionFamilyOfWeylMultiplicity.lean#L15-L39). Avec les deux entrées externes en hypothèses, [CyrilumiDegres.lean](CyrilumiDegres.lean) aboutit à l’égalité exacte pour chaque ligne, à partir du seuil commun.

**Antériorité.** L’[identité du degré à grand écart](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FormalDegreeEqHarishChandraOfGap.lean#L11-L35) est déjà établie dans la preuve longue avec un autre seuil. Nous ne revendiquons ni cette identité ni une amélioration de ce seuil. La question étudiée ici est la perte de volume admissible dans la descente de CYRILUMI.

## 3. Comparaison des deux implications

Dans [CyrilumiRealisation.lean](CyrilumiRealisation.lean), les deux voies aboutissent à la condition de descente avec $B=0$. Elles utilisent ensuite la même implication conditionnelle vers l’hypothèse de Riemann.

| Entrée | Voie A, données conservées | Voie B, grands écarts |
|---|---|---|
| Théorème | `rh_of_recorded` | `rh_of_gaps` |
| Données de la classe | `Recorded`, pour tous les $x$ au-delà du seuil de construction | `Approximated`, pour tout $x$ suffisamment grand, avec un seuil commun par famille |
| Hypothèses externes | Comparaison volume-masse dans le cas défini et formule des rapports de volumes | Existence des séries discrètes et formule du degré à grand écart |
| Comparaison de volumes | On déduit les comparaisons exactes, puis les inégalités de la section 1. | On suppose directement les inégalités de la section 1. |
| Degrés | Identité conservée par la construction | Identité retrouvée à partir des écarts |
| Autres entrées | Quinze champs, contexte, existence des choix et constantes | Les mêmes |

Dans la voie A, `Recorded` regroupe [RealTied](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/BesselHermitianTheta/MinfDensity.lean#L82-L90) et `DsigHC`. Le premier fournit la normalisation du volume. Les deux hypothèses externes sont énoncées dans [MassRatioUnfoldedOfTheoremTwo](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/MassRatioUnfoldedOfTheoremTwo.lean#L12-L14).

- La comparaison au rang $k$ s’obtient sur les espaces de signature $(k,0)$. Pour situer cette entrée, voir la [décomposition en classes](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/GlobalTheory/GL5/FamilyMassVolumeIdentityOfClassDecomp.lean#L330), les [masses du genre](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GenusMassStdAll.lean#L10-L11) et les [doubles classes](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DoubleCosetsMassLevel.lean#L10).
- La [formule de rapport](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/CompanionTheory/AutomorphicTheory/SiegelUnitTheory/VolumeSignatureIndependent.lean#L9-L13) permet, via [l’identité arithmétique et l’inversion du rapport](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/ThickPlacesCorollaryOfAnyTranslate.lean#L2330-L2352), de fournir les $m-1$ étapes de la descente avec perte nulle.

La [description des points construits](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L250-L276) et le [transport des identifications](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RealTiedSetDiv.lean#L8-L25) indiquent où chercher `Recorded` dans la construction complète. L’observation de ces sources ne prouve pas qu’une classe arbitraire admise par la réduction possède ces témoins.

Il serait trompeur d’interpréter le passage de seize à quinze champs comme la disparition de toute difficulté sur les volumes. Les deux théorèmes rendent explicites **les hypothèses qui remplacent le champ de descente**. Dans les deux cas, la construction effective des familles avec toutes les propriétés exigées reste à vérifier.

## 4. Contrôles et limites

Dans un environnement Lean 4.33.1 avec Mathlib, le calcul indépendant de la section 1 se vérifie avec les commandes suivantes.

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiReserve.olean CyrilumiReserve.lean
leanchecker --verbose CyrilumiReserve
```

Les autres fichiers Lean de cette étape utilisent aussi les adaptations locales de la preuve longue et les fichiers de travail des étapes précédentes. Les six modules de preuve ajoutés ont été compilés, puis relus avec `leanchecker`. Les résultats des relevés d’axiomes et de l’[audit des dépendances](AuditDegres.lean) sont réunis dans le [journal](CONTROLE-DEGRES.md).

L’audit compare les deux parcours de preuves dans 35 modules locaux, puis suit aussi les types et les modules chargés sous les préfixes `Formalism`, `Development`, `ReciprocityTheory` et `PI`. Les deux parcours utilisent la descente et le partage de la marge. Seule la voie A utilise la conversion des mesures. Seule la voie B utilise le calcul d’écart et le théorème d’orthogonalité dans ce périmètre.

Ces contrôles portent sur les implications telles qu’énoncées. Les modules amont qui prouvent les quatre entrées externes n’ont pas été intégralement recompilés ni reliés ici à ces implications. La vérification locale ne certifie pas l’existence de toutes les familles et ne constitue pas une preuve inconditionnelle de l’hypothèse de Riemann.
