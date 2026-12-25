# H4 — Une minoration de volume suffit avec les données de taille

**CYRILUMI · 25 décembre 2026 · Réduction conditionnelle**

Projet de Cyril Szymanski avec ChatGPT et Codex. Cette note précise deux entrées de la [réduction conditionnelle](REDUCTION-CONDITIONNELLE.md), les champs `pair` et `slopes`. Elle utilise les objets de la preuve longue d’Alpöge et Claude, version `ab0b7522`.

**Résultat.** Pour établir les deux bornes de niveau de H4, il suffit d’une minoration du logarithme d’un rapport de volumes pour chaque mot, en présence de `TuSize` et des identités du modèle. Pour le calcul des pentes, seule la borne supérieure de niveau intervient, avec les autres estimations de pente et de caractère précisées ci-dessous. Ces implications évitent de supposer une borne sur les différences de niveaux entre mots.

## 1. Partir d’un seul mot

Soit $u$ un mot. Dans les notations de [GapAtLeast](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/GeneralLinearActions/GapAtLeast.lean#L88-L99) et [DataKernels](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalRingCardinality/DataKernels.lean#L157-L162), on écrit

$$
\ell_u=\frac1{fk}\log\frac{D_\star}{d_\star(u)}=\log X_u,
\qquad T_u^\star=X_u\Gamma_u^{-2/(fk)}.
$$

L’identité entre ces deux expressions de $\ell_u$ utilise les identifications de volumes de la famille. Notons $L=x^\varepsilon$, $L_a$ la quantité `L.La`, $G=g_0g_1$, et, pour les poids réalisés $w(j,\rho)=w_{j+1}(\rho)$,

$$
A=\sum_{j=0}^{m-1}\frac1f\sum_\rho\log\left(\frac{w(j,\rho)v}{\pi}\right)+m\log G,
\qquad P(y)=y+\frac{m^2y}{k}.
$$

L’hypothèse `VolumeLower` demande des constantes $C,x_0$ telles que pour tout $x\ge x_0$, tout indice de la famille et chaque $u$,

$$
A-C P(L)\le \ell_u.
$$

C’est la partie inférieure de [StandardLattice.Conclusion5](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/StandardLattice.lean#L524-L531) spécialisée aux poids réalisés. La déduction ci-dessous ne demande ni la borne supérieure sur $\ell_u$ ni le contrôle [VandermondeVariationBound](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/StandardLattice.lean#L542-L547). Pour obtenir cette spécialisation depuis une borne générique, il faut naturellement justifier les conditions d’application de cette dernière aux poids choisis.

D’une part, $T_u^\star\le T_u$ et $\log\Gamma_u/(fk)\le1$. Le second fait est déduit des conditions de taille du modèle, comme dans [JointsL](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L165-L179). Il vient

$$
\log T_u\ge \ell_u-\frac{2\log\Gamma_u}{fk}
\ge A-C P(L)-2.
$$

D’autre part, la clause [TuSize](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/ParamsHeightRankConstant.lean#L180-L182), déjà fournie par `DesignExists`, donne $\log T_u\le BmL$ avec $B=F.C_{\rm Tu}$. Le modèle donne $1\le L\le L_a$. Pour $C'=\max(C,B,0)+2$,

$$
\boxed{A-C'P(L_a)\le\log T_u\le C'mL}.
$$

Le terme $2$ est absorbé puisque $P(L_a)\ge1$. Cette démonstration tient pour chaque $u$ séparément, avec le même $C'$. Dans [JointsL, lignes 130–142](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L130-L142), la comparaison de deux mots intervient dans la troisième clause du comptage. Cette troisième clause ne figure pas dans la conclusion que nous utilisons.

## 2. Quelle borne intervient dans les pentes ?

Les projections des [lignes 10–32 de SlopesMFOfCountFam](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SlopesMFOfCountFam.lean#L10-L32) et des [lignes 1735–1742 de JointsL](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1735-L1742) retiennent la borne supérieure individuelle du niveau. Le nouveau lemme `slopes_from_upper` expose celle-ci comme seule condition de niveau, appelée `LevelUpper`.

Les autres conditions restent importantes.

- `ChosenQD` fournit notamment le contrôle de la dérivée logarithmique à 1.
- [ConclusionF5 et ConclusionF6](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/FlipTwoThree.lean#L442-L456) portent sur la pente moyenne et la pente maximale. Elles restent à établir uniformément dans la classe visée.
- `Columns` demande l’existence des données de colonnes `ColVal` pour chaque indice et chaque mot au-delà d’un seuil.

Le calcul [SevenLogLeLOfPowerBound](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L698-L756) fournit les contraintes numériques et les conditions sur les poids. Le passage par [JointsL](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1693-L1733) donne alors `SlopesMF`. L’usage de la minoration de H4 subsiste dans le calcul centré qui suit cette étape.

## 3. Portée du raccord

Dans le théorème `rh_of_volume`, les champs `pair` et `slopes` du [tableau des quatorze estimations](REDUCTION-CONDITIONNELLE.md) sont remplacés par quatre entrées. Elles sont toutes formulées pour la même classe de familles admissibles.

```lean
lower : Closed 𝒞 fun Fm _ => VolumeLower Fm
f5 : Closed 𝒞 fun Fm _ => ConclusionF5 Fm
f6 : Closed 𝒞 fun Fm _ => ConclusionF6 Fm
cv : Closed 𝒞 fun Fm _ => Columns Fm
```

Les douze autres champs restent inchangés. Le théorème obtenu comporte donc seize conditions groupées dans `VolumeEstimates`, en plus de la classe, des conditions sur les constantes, de `contextOne` et de `DesignExists`. Ces conditions n’ont pas toutes été démontrées. Le résultat identifie des hypothèses suffisantes plus proches des données de départ. Il ne prouve aucune réduction de la longueur totale de la preuve de référence.

Les définitions et la conclusion correspondantes dans le fichier de travail sont les suivantes.

```lean
def VolumeLowerAt (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ u, StandardLattice.lowB D L.sc C (fun j ρ => wj D (j+1) ρ) ≤ StandardLattice.logXuD D u

def VolumeLower {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, VolumeLowerAt (Fm.D x i) (Fm.L x i) C

theorem rh_of_volume (𝒟 : FamClass) (la Cabs C0 : ℝ)
    (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0)
    (ctx : contextOne 𝒟 la) (design : DesignExists 𝒟 C0)
    (s : VolumeEstimates (Ready 𝒟 C0) Cabs C0) : RiemannHypothesis :=
  rh_of_prior 𝒟 la Cabs C0 hla hCabs hC0 ctx design
    ⟨s.number,s.eta,s.irr,s.small,s.division,s.rank,s.gr,s.spec,s.wall,s.ram,
      pair_field 𝒟 C0 s.lower,s.f5,s.f6,s.cv,s.places,s.losses⟩
```

## 4. Vérification

Les fichiers de travail `Pentes` et `Niveaux` ont été compilés avec Lean 4.33.1 et rejoués avec `leanchecker`. Le premier adapte la partie des pentes de [JointsL](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1367-L1742), [FrameCodeOfAdditive](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/FrameCodeOfAdditive.lean#L145-L182) et [SlopesMFOfCountFam](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SlopesMFOfCountFam.lean). Le second adapte le [calcul des niveaux](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L14-L142) et la [minoration du discriminant](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L594-L617). Le calcul par mot garde la normalisation du rapport de volumes et ne suppose plus le paquet complet des bornes du cinquième théorème.

[AuditNiveaux.lean](AuditNiveaux.lean) et le [journal de contrôle](CONTROLE-H4.md) précisent les dépendances suivies depuis le théorème conditionnel. Le premier parcours suit les preuves sur 24 modules locaux, le second étend l’examen aux types et aux modules de la preuve longue indiqués dans le fichier. Le second parcours retrouve `VolumeLower` et `LevelUpper`. Il ne rencontre ni `VandermondeVariationBound`, ni `PartFiveFamilyBounds`, ni `CountF`, ni `LinkDIV`. Cette observation porte sur les déclarations nommées dans le périmètre inspecté. Le contrôle des axiomes pour `rh_of_volume` affiche uniquement `propext`, `Classical.choice` et `Quot.sound`.

Le script d’audit nécessite les modules locaux de la phase V et leurs adaptations. Cette note et ce journal ne suffisent pas à les générer. Les résultats portent sur la réduction conditionnelle de CYRILUMI. Ils ne constituent pas une vérification extérieure de cette voie.
