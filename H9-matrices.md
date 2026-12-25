# H9 — Quand les inclusions entre réseaux suffisent-elles ?

**CYRILUMI · 25 décembre 2026 · Deux résultats conditionnels et un contre-exemple**

Cyril Szymanski avec ChatGPT et Codex. Les constructions arithmétiques et les projecteurs utilisés ici sont ceux de la formalisation d’Alpöge et Claude, version `ab0b7522`. Cette note précise le [transfert entre les réseaux de lignes](H9-lignes.md). Nous distinguons deux jeux de données pour le même problème de dénominateurs.

| Données disponibles en plus des hypothèses de représentation et de métrique | Décalage suffisant dans le transfert |
|---|---:|
| Compatibilité des matrices et moyennes locales sur le réseau principal | $\log(h_0h_1)$ |
| Stabilité du réseau principal et inclusion après multiplication par un entier $r\ge1$ | $\log(h_0h_1r^2)$ |
| Stabilité et inclusion avec $r=h_0$, comme dans `SandAt` | $\log(h_0^3h_1)$ |

Dans chaque cas, si $t$ désigne le décalage, on a pour tout $T$ la comparaison $P_{R_1}(T+t)\le N P_{R_0}(T)$ des sommes réelles des excès de pente. Le coefficient $N$ reste une borne supérieure des multiplicités des blocs. Le contre-exemple de la section 3 montre que supprimer l’hypothèse locale en gardant toujours le premier décalage serait incorrect.

## 1. Partir des matrices locales

Le [premier argument](H9-combinaisons.md) utilisait trois conditions sur des ensembles locaux. Le lemme `rows_of_glue` de [CyrilumiMatrices.lean](CyrilumiMatrices.lean) construit maintenant le témoin `Rows` à partir des définitions originales [`matLat`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/QuotientMetricDivisors/Statement.lean#L82-L84) et [`glueLat`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/QuotientMetricDivisors/LatticeGlueUnique.lean#L11-L13).

Pour chaque place finie $w$ du corps $K$, notons $M_w$ et $L_w$ deux sous-modules locaux, et $P_w,Q_w$ leurs matrices de lignes. Le réseau principal $M$ est le recollement des $P_w M_w$. Le réseau de base $R_0$ est celui des $Q_w L_w$. Le mot « recollement » désigne ici l’intersection des localisations. D’après [`locS` et `localization₂`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/HermitianLattices/StatementLat.lean#L40-L66), l’appartenance de $x$ au premier réseau équivaut à

$$
\forall w,\quad \exists d\in\mathcal O_K\setminus\mathfrak p_w,\qquad d x\in P_w M_w .
$$

Le lemme `glue_iff` de [CyrilumiLocal.lean](CyrilumiLocal.lean) passe des scalaires de l’anneau à leurs images dans le corps. Il ne fait pas de choix simultané d’un dénominateur commun.

Soient $J_1,J_0$ les deux plongements et $p_0$ le projecteur de caractère au niveau de base. On suppose $J_1R_1\subseteq M$ et $M$ stable sous les translations. Pour chaque place on demande une matrice $J_w$ telle que

$$
J_0 Q_w=P_w J_w,\qquad
\forall z\in M_w,\quad \exists y\in L_w,\qquad
h_0p_0 P_wz=P_wJ_w y.
$$

La compatibilité de gauche est la forme matricielle de [`PJt`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/InBlock.lean#L115-L120). La seconde égalité est la forme de [`avg_b`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/RowGSurj.lean#L159-L166) après identification des projecteurs. Le lemme `avg_image` en déduit $h_0p_0(P_w M_w)\subseteq J_0(Q_wL_w)$. Les trois conditions locales du premier argument sont alors réunies.

Pour les places infinies, `from_embedding` déduit $\|J_i x\|^2=h_i\|x\|_i^2$ de l’égalité des formes avec le cadre ambiant multiplié par $\sqrt{h_i}$. Les conventions sont celles de [`EmbAt`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/GlobalTheory/DivPassage.lean#L70-L74) et de [`scaleFrame`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/BranchSandwichDivisors/StatementL.lean#L25-L26). Dans le code, `kFrame` à valeur constante réalise cette même multiplication.

Ce résultat utilise les vraies opérations de formation des réseaux. Les matrices, les identifications, les hypothèses de représentation, la stabilité et les deux relations locales sont encore des entrées. L’application automatique à chaque donnée `In3` et le transport vers chaque `D7` ne sont pas établis par `rows_of_glue`.

## 2. Si l’on ne conserve que l’inclusion globale

Conservons $J_1R_1\subseteq M$ et la stabilité de $M$. Supposons donné un entier $r\ge1$ tel que

$$
r\big(M\cap\operatorname{im}p_0\big)\subseteq J_0R_0 .
$$

Lorsque l’on dispose aussi de l’inclusion inverse sans facteur, cet entier annule le quotient de $M\cap\operatorname{im}p_0$ par $J_0R_0$. Il n’est pas nécessaire que $r$ soit l’ordre de ce quotient.

La [formule du projecteur](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/TransferStatement.lean#L30-L32) donne $h_0p_0 M\subseteq M$. En effet, multiplier par $h_0$ laisse une somme de translations à coefficients entiers. On peut donc définir des applications intégrales par

$$
J_0 f_g(x)=r h_0 p_0\rho(g)J_1x .
$$

Le carré de la norme d’opérateur est majoré par $r^2h_0h_1$. Les combinaisons par blocs utilisent toutes le même facteur non nul $r h_0$. La séparation et le nombre de coordonnées restent inchangés. Le théorème `index_total` dans [CyrilumiIndice.lean](CyrilumiIndice.lean) donne la comparaison annoncée, sans donnée de moyenne locale. C’est une voie distincte pour obtenir la borne sur $P$.

**Dépendance en $r$.** Dans le cadre général de cette section, la correction $2\log r$ ne peut pas être diminuée uniformément. Prenons le groupe trivial, $K=\mathbb Q(i)$, $M=R_1=\mathbb Z[i]$, $R_0=r\mathbb Z[i]$ et les plongements identiques sur $K$ avec la même norme. Alors $h_0=h_1=N=1$. L’écart des pentes normalisées est exactement $2\log r$. En prenant pour seuil la pente de $R_0$, tout décalage plus petit donnerait un membre de gauche positif et un membre de droite nul. Cet exemple concerne l’inclusion avec $r$ libre. Il ne prouve aucune optimalité pour les sous-groupes de la construction arithmétique.

**Cas des données de taille visées.** L’[inclusion de `SandAt`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/GlobalTheory/DivPassage.lean#L76-L78) donne $r=h_0$. Si $h_1\le h_0$, $h_0^2\le G$ et $\log G\le4b$, on obtient sur papier

$$
\log(h_0^3h_1)\le4\log h_0\le 2\log G\le8b.
$$

Ce coût tient encore dans le [calcul uniforme à cinq majorations](H9-lignes.md) pour $m\ge2$ et $x^\varepsilon\ge1$. Même avec les seules tailles $h_i\le G$ et $\log G\le4b$, il est au plus $16b$, absorbable dès que $x^\varepsilon\ge2$ pour $m\ge2$. Ces observations supposent toujours les autres bornes de la grille, $5W\le R$ et des paramètres communs aux translatés. Le remplacement de la branche locale par cette branche globale dans le théorème final n’est pas formalisé ici.

## 3. Un exemple qui sépare les deux hypothèses

Prenons $K=\mathbb Q(i)$, $\mathcal O=\mathbb Z[i]$ et $M=\mathcal O^3$ avec la norme usuelle. Le groupe $\Gamma$ est engendré par la permutation cyclique des trois coordonnées et les quatre changements de signes diagonaux de déterminant un. Il est d’ordre $G=12$ et préserve $M$. Sa représentation est absolument irréductible. Les trois caractères du sous-groupe diagonal sur les axes sont distincts et la permutation cyclique échange transitivement les axes. Pour la même raison, tout endomorphisme qui commute au groupe est scalaire.

Choisissons les caractères triviaux. Le sous-groupe de base est engendré par la permutation cyclique, d’ordre $h_0=3$. L’autre est engendré par $\operatorname{diag}(1,-1,-1)$, d’ordre $h_1=2$. Leurs droites fixes sont portées par $u=(1,1,1)$ et $v=(1,0,0)$. Il y a un seul bloc et $N=1$.

Identifions les deux réseaux à leurs images

$$
J_0R_0=3\mathcal O u,\qquad J_1R_1=\mathcal O v .
$$

Les deux encadrements de `SandAt` sont satisfaits. Les intersections avec le réseau principal sont $\mathcal O u$ et $\mathcal O v$. Pourtant $3p_0v=u\notin3\mathcal O u$. L’inclusion requise pour la première borne échoue.

On peut en vérifier l’effet sur les pentes elles-mêmes. Dans la norme ambiante divisée par $\sqrt{h_i}$, les carrés des normes des générateurs $3u$ et $v$ sont respectivement $9$ et $1/2$. Chaque réseau est de rang un sur $K$. Ses pentes normalisées se répètent avec la même valeur, car tout sous-réseau non nul est d’indice fini et ne peut augmenter le degré à rang fixé. Le changement de métrique entre les deux copies de $\mathcal O$ donne donc

$$
\mu_1-\mu_0=\log(9/(1/2))=\log 18>\log 12>\log 6 .
$$

Au seuil $T=\mu_0$, le membre de droite du transfert est nul. Celui de gauche est strictement positif avec le décalage $\log(h_0h_1)=\log6$, et même avec $\log G$. Le contre-exemple concerne les seules inclusions et la stabilité. Il ne concerne ni les réseaux satisfaisant la moyenne locale de la section 1, ni une famille particulière de `D7`.

Le [script exact](exemple_inclusions.py) vérifie les identités de groupe, les traces, les vecteurs fixes, la moyenne défaillante et le rapport des normes au carré. Le raisonnement sur les pentes est donné sur papier.

## 4. Portée

Les trois modules de cette étape sont vérifiés dans Lean 4.33.1 et relus par `leanchecker`. Le [journal](CONTROLE-MATRICES.md) précise les contrôles. Les deux voies fournissent des critères suffisants pour un terme du budget de H9. Leur application aux données arithmétiques effectives et les autres étapes de la [réduction conditionnelle](REDUCTION-CONDITIONNELLE.md) restent nécessaires pour une démonstration complète de l’hypothèse de Riemann par CYRILUMI.
