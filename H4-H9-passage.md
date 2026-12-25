# H4 et H9 — Ce qui change quand on modifie les réseaux sources

**CYRILUMI · 25 décembre 2026 · Deux implications conditionnelles**

Cyril Szymanski avec ChatGPT et Codex. Cette note relie la [descente de H4](H4-degres.md), le [coût du quotient de H9](H9-quotient.md) et les [tests de base](H9-base.md). Elle utilise les données de la [preuve longue d’Alpöge et Claude, version ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522).

**Résultat.** Lors du changement des réseaux sources par `setDiv`, la comparaison globale des volumes et des degrés de H4 reste identique. Pour H9, une fois le réseau cible fixé, on peut majorer la variation de coût à partir de la seule proportion de pentes strictement sous le seuil final. Lorsque les tests de base donnent un seuil de coût nul, cette majoration fournit une condition de rang suffisante pour H9.

## 1. Une variation signée

Pour une liste de $d>0$ pentes normalisées $y_j$, avec répétitions, écrivons

$$
C(s)=\frac{1}{d}\sum_j(s-y_j)_+,\qquad
p(s)=\frac{1}{d}\#\{j:y_j<s\}.
$$

Pour tous réels $s,t$, même si $t<s$,

$$
p(s)(t-s)\le C(t)-C(s)\le p(t)(t-s).
$$

En effet, pour $y_j<s$, on a $(t-y_j)_+-(s-y_j)_+\ge t-s$. Pour $y_j\ge s$, la différence est positive ou nulle. La somme donne la première inégalité. On obtient la seconde en échangeant $s$ et $t$. Si $p(s)=p(t)$, les deux expressions extrêmes coïncident.

**Pourquoi la part finale compte.** Avec la seule pente $0$, passer du seuil $0$ au seuil $1$ coûte $1$, alors que la proportion initiale vaut zéro. Ce contre-exemple est vérifié dans [CyrilumiVariation.lean](CyrilumiVariation.lean). La majoration finale peut aussi être stricte. Pour les deux pentes $0,2$ et les seuils $1,3$, le coût augmente de $3/2$, entre les bornes $1$ et $2$. Le calcul ne donne donc en général qu’un critère suffisant.

L’argument mathématique est la convexité élémentaire de la partie positive. Nous ne revendiquons pas de priorité sur ce fait.

## 2. Le réseau qui reste fixe

Dans [setDiv](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/SetUnipotentTranslate.lean#L25-L31), on remplace les sous-modules sources et leurs hauteurs, puis on recalcule la borne auxiliaire. Notons $D$ la donnée initiale et $E$ la donnée obtenue. Le corps de nombres et le réseau de lignes $RR$, avec sa métrique et son dual, restent inchangés.

Le point construit applique précisément cette opération aux [sous-modules et hauteurs prescrits](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/SetUnipotentTranslate.lean#L372-L405). L’opération de [CyrilumiPassage.lean](CyrilumiPassage.lean) a été comparée dans Lean à une extraction locale de ces sept lignes de définition. Les deux expressions sont égales par réduction. Une égalité entre les couples dépendants donne alors l’égalité de leurs premières composantes.

Soit $\sigma_D$ la moyenne des $\mu_u-h_u$ pondérée par les rangs des sources, et $\sigma_E$ la moyenne recalculée après le changement. On ne suppose pas que ces poids restent les mêmes. Soient $w$ et $R$ les coupures initiale et finale. On applique la section 1 avec

$$
s=\sigma_D-w,\qquad t=\sigma_E-R,\qquad
y_j=2\nu_j(RR^\vee)+g_K,
$$

où $g_K$ est la constante de normalisation et $\nu_j$ désigne une pente réelle. Sous la condition de rang complet `RRFull`, le coût de H9 est $C(t)$, par l’identité du quotient. La part $p(t)$ s’écrit

$$
p(t)=\frac{\operatorname{rk}_{\mathbb R}
\big(RR^\vee/(RR^\vee)_{\ge (t-g_K)/2}\big)}
{\operatorname{rk}_{\mathbb R}(RR^\vee)}.
$$

Le cran de Harder–Narasimhan contient les pentes égales au seuil. Le quotient les exclut. Le lemme `share_as_rank` justifie cette lecture des rangs. Le calcul principal utilise directement le comptage strict.

On obtient donc le majorant

$$
C(t)\le C(s)+p(t)\big[(\sigma_E-R)-(\sigma_D-w)\big].
$$

Si $w=R$, une diminution de la moyenne des sources donne une correction négative ou nulle. La somme sur les translatés conserve ces signes.

## 3. Ce que fournit la grille

Sur $RR$, soit $P_D(T)$ la somme des excès positifs des pentes normalisées au-dessus de $T$. Son annulation équivaut à une borne uniforme sur ces pentes au seuil $T$. Cette borne peut être moins restrictive que celle qui annulerait le coût final. La donnée `HasGrid` comprend un réseau auxiliaire de type fini, une matrice injective envoyant le réseau de lignes dans ce réseau, la métrique ajustée et les inégalités de hauteur et de dénominateurs. La définition complète est dans [CyrilumiGrille.lean](CyrilumiGrille.lean).

En notant $m_\kappa$ la moyenne des logarithmes des facteurs de métrique, le [calcul de base](CyrilumiBase.lean) donne, sous ces conditions,

$$
T=H-m_\kappa,\qquad P_D(T)=0.
$$

Par [dualité](H9-primal.md), la coupure $w=\sigma_D+T$ donne $C(-T)=0$. La section 2 entraîne alors

$$
\boxed{C(\sigma_E-R)\le p(\sigma_E-R)(\sigma_E+T-R).}
$$

Si $\sigma_E+T-R\le0$, le membre de gauche est nul, et la part strictement active aussi. Si $\sigma_E+T-R>0$, seule la fraction des directions actives multiplie le dépassement. La pente maximale du réseau auxiliaire intervient dans les tests. L’estimation ne suppose pas de borne préalable sur la pente maximale de $RR$.

**Attention aux deux niveaux.** Dans `HasGrid`, la matrice doit agir sur le réseau de lignes utilisé dans le calcul de H9. Une grille construite sur un réseau de base distinct ne suffit pas. Le [calcul de la preuve longue sur les deux niveaux](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L163-L207) fait intervenir deux réseaux de lignes et leurs cadres respectifs. Le changement `setDiv` de la section 2 ne réalise pas ce passage. Il faudrait identifier le bon réseau ou transporter les estimations avec leurs pertes. De plus, $H$ dans les tests et $R$ dans H9 peuvent correspondre à des exposants différents.

**Exemple numérique.** Soient dix pentes du dual, une égale à $-5$ et neuf égales à $0$. Avec $T=5$ et $\sigma_E-R=-3$, le coût de départ est nul. Le dépassement est $2$ et une seule direction est active. La borne et le coût valent tous deux $1/5$. Ce profil illustre le calcul sur une liste de réels. Il ne prouve pas l’existence d’un réseau arithmétique possédant ce profil.

## 4. La condition à démontrer sur les familles

Pour chaque translaté $i$ du groupe fini $A$, on conserve une donnée de départ $D_i$ et une donnée finale $E_i$. Le réseau de lignes reste fixe pour ce couple. Il peut varier d’un translaté à l’autre. On pose $R=x^{C_H}b$ et on utilise le budget ponctuel issu de la [réduction conditionnelle](REDUCTION-CONDITIONNELLE.md).

La voie par la grille demande des témoins pour chaque $T_i$ et l’estimation

$$
\frac1{|A|}\sum_{i\in A}
p_i(\sigma_{E_i}-R)\,(\sigma_{E_i}+T_i-R)
\le 2m^2 b x^\varepsilon.
$$

La moyenne extérieure est uniforme. Les rangs interviennent à l’intérieur de chaque terme. Le budget $2m^2 b x^\varepsilon$ est celui de `model_budget_each`. La [première note sur les translatés](H9-translates.md) utilisait le budget plus petit $6b$.

La voie générale autorise, pour chaque translaté, soit $w_i=R$, soit une coupure $w_i$ dont le coût initial est nul. Elle demande la même inégalité moyenne pour le majorant de la section 2. La voie par la grille en est un cas particulier. Les déplacements signés ne permettent pas de compenser un coût final positif par un coût final négatif, puisque chaque coût final est positif ou nul.

| Étape Lean | Ce qui est établi | Ce qui reste à produire |
|---|---|---|
| `stable` | Préservation du rang complet de $RR$, de la comparaison globale de H4 et des identifications utiles | Les réseaux de départ et les identifications sur ces réseaux |
| `division_before` | Le majorant signé suffit pour le budget de H9 | Sa borne moyenne et les autres données de division |
| `before_of_grid` | Les tests de grille et la condition de rang donnent le majorant voulu | Les matrices, les bornes arithmétiques et la moyenne de la section 4 |
| `rh_of_before` et `rh_of_grid` | Les hypothèses explicitées conduisent à `RiemannHypothesis` | Leur réalisation simultanée pour la classe de familles retenue |

Les fichiers [CyrilumiRemontee.lean](CyrilumiRemontee.lean) et [CyrilumiFamilleGrille.lean](CyrilumiFamilleGrille.lean) utilisent le même choix `Origin` pour H4 et H9. Le prédicat `Available` exige les identifications pour tous les indices à partir d’un seuil par famille. Les deux implications gardent les deux entrées de mesure de la [voie A de H4](H4-degres.md), le contexte, les constantes, les choix et quatorze autres champs en plus du champ de division. Dans celui-ci, `DivisionSansComparaison` reste à établir.

## 5. Ce qui a été contrôlé dans la construction

La preuve longue contient déjà le [transport de RealTied](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RealTiedSetDiv.lean#L8-L25). Le présent contrôle ajoute au même passage la conservation de `DsigHC` et de `Aggregate`, puis la variation du coût.

Pour situer les hypothèses, voici les points de la source qui indiquent comment chercher les témoins.

- [BPt et sa projection](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L67-L85) donnent accès au point de départ et au point modifié.
- Dans [Core](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/RationalRootsDef.lean#L38-L55), les champs `real` et `dsig_eq` donnent les données de mesure et de degré. Voir aussi la [définition du degré](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Definitions/Foundations/CdScaleTieIff.lean#L79) et les [projections après assemblage](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AssembleLattice.lean#L163-L182).
- [Built et cls_at](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ValidForConstructedPointClassesEventuallyWorking.lean#L250-L276) décrivent l’égalité dépendante à projeter.

La vérification locale de la projection et de `setDiv` ne couvre pas toute la chaîne depuis `cls_at` jusqu’à `Available`. Les références aux autres fichiers situent les entrées à contrôler. Les témoins de la grille sont des données algébriques abstraites avec des inégalités. Leur existence pour les lignes construites n’est pas démontrée ici.

## 6. Relecture et portée

Les six modules de preuve de cette étape, dont une comparaison locale avec `setDiv`, ont été compilés sous Lean 4.33.1 et relus par `leanchecker`. Les [résultats du contrôle](CONTROLE-PASSAGE.md) précisent les axiomes et les dépendances observées par [AuditPassage.lean](AuditPassage.lean). La comparaison avec `setDiv` est effectuée séparément de la preuve générale.

[CyrilumiVariation.lean](CyrilumiVariation.lean) ne dépend que de Mathlib. [CyrilumiPassage.lean](CyrilumiPassage.lean) et [CyrilumiGrille.lean](CyrilumiGrille.lean) utilisent en outre les fichiers publics de calcul des quotients et de la grille. Les deux modules qui traitent les familles et l’audit nécessitent également les adaptations de travail des étapes précédentes.

Les deux implications sont conditionnelles. Le contrôle n’établit ni l’existence des familles avec toutes les propriétés requises, ni une démonstration complète de l’hypothèse de Riemann par CYRILUMI.
