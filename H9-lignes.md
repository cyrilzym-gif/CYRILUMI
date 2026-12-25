# H9 — Des données locales au budget de division

**CYRILUMI · 25 décembre 2026 · Réduction conditionnelle**

Cyril Szymanski avec ChatGPT et Codex. Cette note assemble les [trois arguments sur les combinaisons](H9-combinaisons.md). Les résultats de représentation proviennent de la formalisation d’Alpöge et Claude, version `ab0b7522`. La réalisation arithmétique des données d’entrée dans toute la famille reste à vérifier.

## Le résultat assemblé

Dans [CyrilumiLignes.lean](CyrilumiLignes.lean), la proposition `Rows` décrit deux réseaux $A=R_1$ et $B=R_0$, deux plongements dans une même représentation unitaire, les données de blocs et trois propriétés locales. Le théorème `rows_total` suppose en outre que ces deux réseaux sont de type fini et que leurs cadres sont inversibles. La liste détaillée est celle des sections 3 et 4 de la note précédente.

Le théorème `rows_total` construit les applications de transfert. Il donne, pour tout seuil $T$, avec $\ell_*=\log(h_0h_1)$,

$$
P_{R_1}(T+\ell_*)\le N\, P_{R_0}(T).
$$

Dans cette formule, $P_R(T)$ est la somme des excès positifs des pentes normalisées au-dessus de $T$ avec leurs multiplicités réelles. Elle vaut $[K:\mathbb Q]$ fois la quantité du [critère commun](H1-H9-critere.md). Le choix de $N$ demande seulement que chaque multiplicité $n_s$ soit au plus $N$. Les deux $h_i$ sont les ordres des sous-groupes. Ni la hauteur des applications de transfert ni l’existence de $N$ combinaisons séparantes ne figurent parmi les hypothèses de `Rows`.

### Quatre propriétés déduites des preuves existantes

La [séparation](CyrilumiSeparation.lean) est formulée avec des hypothèses générales pour rendre son argument indépendant des preuves choisies. Dans `rows_total`, quatre résultats sont fournis directement par la preuve longue.

| Propriété | Rôle | Preuve utilisée |
|---|---|---|
| `IdemE` | Isoler les blocs par des projecteurs deux à deux de produit nul | [`idemE`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/FinrankIntSelf.lean#L246-L259) |
| `IdemP` | Commuter les projecteurs centraux avec les translations et les projecteurs de caractère | [`idemP_of`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/FinrankIntSelf.lean#L260-L300) avec [`charFacts`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/TraceOfDiag.lean#L120-L188) |
| `Core` | Reconstruire un vecteur du bloc à partir de $n_s$ coordonnées | [`core_of`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/ExistsStrictHenselianAbsolutelyClosedLocalRing.lean#L149-L220) avec [`keyZero` et `schur`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/FinrankIntSelf.lean#L197-L245), `charFacts` et la propriété précédente |
| `Metric` | Majorer les normes d’opérateur des translations suivies du projecteur | [`metric`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/OpNormAtLeOfPoints.lean#L247-L309) |

La construction des preuves de ces quatre résultats est donc attribuée aux auteurs de la preuve longue. Notre calcul porte sur leur utilisation pour le transfert des excès de pente et sur leur raccord avec les coûts des tests.

## Exemple où aucune translation ne suffit

Prenons $K=\mathbb Q(i)$ et le groupe des huit symétries du carré, multiplié par un groupe d’ordre deux. Dans $K^4$ écrivons deux blocs de dimension deux. Dans chacun, $r$ est le quart de tour $(x,y)\mapsto(-y,x)$ et $s$ la réflexion $(x,y)\mapsto(x,-y)$. Le générateur central $z$ du facteur supplémentaire vaut $+1$ sur le premier bloc et $-1$ sur le second.

Les deux blocs sont irréductibles. Une droite stable par $s$ serait un axe et $r$ échange les axes. Une matrice commutant avec $s$ est diagonale et la commutation avec $r$ la rend scalaire. Les caractères diffèrent sur $z$. Les deux sous-groupes sont engendrés respectivement par $s$ et $sz$, avec caractères triviaux. Chacun fixe une droite dans chaque bloc, donc $N=1$.

Prenons le réseau principal $\mathbb Z[i]^4$ et deux copies de $\mathbb Z[i]^2$ plongées par $J_0(a,b)=(a,0,b,0)$ et $J_1(a,b)=(a,0,0,b)$. Leurs normes sont les normes usuelles divisées par $\sqrt2$. Ici $2p_0=1+s$. La relation $J_0 f_g=2p_0 gJ_1$ donne seulement quatre matrices distinctes parmi les seize translations,

$$
\pm\operatorname{diag}(2,0),\qquad \pm\operatorname{diag}(0,2).
$$

Toutes sont de rang un et de norme au carré $4=h_0h_1$. Pourtant $f_1-f_r=2I$ est injective. On peut même choisir $(f_1-f_r)/6=I/3$ pour compter les dimensions. Cette dernière combinaison ne préserve pas le réseau entier. C’est précisément le passage aux espaces vectoriels des crans qui autorise ce choix.

Le [calcul Python en fractions exactes](exemple_combinaisons.py) vérifie la fermeture du groupe matriciel, les projections et les seize applications. Il illustre la séparation. Il n’instancie pas les données arithmétiques de la réduction.

## Deux formes de la borne

Prenons $R_1$ égal au réseau de lignes de la donnée initiale $D$ avec `D.RRFull`. Supposons que la donnée modifiée $E$ satisfasse `Adapts D E`, au sens de la [comparaison des modifications](H4-H9-passage.md). Pour lire la formule comme une moyenne, on suppose le rang réel $d$ de $R_1$ strictement positif. On note $\sigma$ la moyenne pondérée des pentes sources diminuées des hauteurs dans $E$, et $R$ le seuil final. Soit $C(\sigma-R)$ le coût dans le dual et $q$ sa proportion de pentes strictement sous ce seuil.

Le théorème `rows_signed` donne pour tout $T$

$$
C(\sigma-R)\le \frac{N}{d}P_{R_0}(T)+q(\sigma+T+\ell_*-R).
$$

### Tests de prix différents

Comme dans la [note sur les prix](H9-prix.md), supposons des tests séparants sur $R_0$ de majorants $p_j$ dans le cadre ajusté par $\kappa$. On note $m_\kappa$ la moyenne des logarithmes des facteurs d’ajustement. Avec $T=u-m_\kappa$, le théorème `rows_envelope` donne pour tout réel $u$

$$
C(\sigma-R)\le
\frac{N[K:\mathbb Q]}{d}\sum_j(p_j-u)_+
+q\big(\sigma+u+\ell_*-m_\kappa-R\big).
$$

Le choix de $u$ peut se faire par le [critère de comptage](CyrilumiPrix.lean). La preuve de la réduction accepte tout seuil pour lequel le budget est satisfait.

### Une grille uniforme

Sous [les hypothèses de grille](H9-base.md), la somme $P_{R_0}(H-m_\kappa)$ est nulle. Comme $0\le q\le 1$, le résultat `rows_grid_cap` donne alors

$$
\boxed{C(\sigma-R)\le
\big(\sigma+H-m_\kappa+\log(h_0h_1)-R\big)_+.}
$$

Le facteur $N$ a disparu du majorant. La borne ne demande plus de mesurer $q$. En particulier, si $R$ atteint la somme $\sigma+H-m_\kappa+\log(h_0h_1)$, le coût de ce translaté est nul. Cela utilise la non-négativité du coût. Un seuil inférieur laisse un dépassement chiffré.

## Ce que les cinq majorations permettraient

La coupure complète fait intervenir $\sigma$, la [moyenne pondérée par les rangs](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalRingCardinality/DataArith.lean#L127-L132). Pour la majorer, le lemme `four_mean` demande un rang total positif et, pour **chaque** mot $i$ de rang positif, une borne $\mu_i\le a_i+g_i+e_i$ où chacun des quatre nombres

$$
a_i,\qquad g_i,\qquad e_i,\qquad -h_i^{\rm source}-m_\kappa
$$

est au plus $W$. Ici $h_i^{\rm source}$ est une hauteur, distincte des ordres $h_0,h_1$. La moyenne donne $\sigma\le m_\kappa+4W$. Un seul mot suffisait pour le plancher dans le [calcul à demi-coupure](H9-depassements.md). Ce raccourci ne justifierait pas une majoration de $\sigma$.

Si la grille donne $H\le W$ et $5W\le R$, le majorant uniforme de la section précédente est au plus $\log(h_0h_1)$. Supposons seulement $\log h_i\le4b$ pour $i=0,1$. Alors pour $b\ge0$, $m\ge2$ et $y\ge1$,

$$
C(\sigma-R)\le8b\le 2m^2 b\,y.
$$

C’est le calcul du lemme `five_budget`. Il accepte comme entrée l’inégalité produite par `rows_grid_cap`. Pour $y=x^\varepsilon$, avec $x\ge1$ et $\varepsilon>0$, et des paramètres $b,m,x$ communs aux translatés, la même borne vaut en moyenne. Cette variante utilise tout le budget de $8b$ disponible lorsque $m=2$ et $y=1$. Elle ne nécessite pas l’injection matricielle qui donne $h_0h_1\le G$.

Pour retrouver aussi les témoins à prix variables de la réduction ci-dessous, on peut sur papier répéter la même injection de grille pour les coordonnées d’une base de son but. Avec les prix constants $p_j=H$ et $u=H$, la somme des excès de prix est nulle. Le terme signé restant est majoré par la partie positive utilisée ci-dessus. Il faut conserver les identifications des paramètres sur toute la famille. Ni la taille de $W$ ni l’existence de cette grille ne découlent du calcul scalaire.

## Ce qui reste à établir

Dans [CyrilumiFamilleLignes.lean](CyrilumiFamilleLignes.lean), `OfferedRows` demande les données `Rows`, les tests et un majorant de la formule à prix variables. Pour tout $x$ assez grand, `RowsBudget` exige `DivisionSansComparaison` à chaque indice. Dans les fenêtres considérées, il exige en outre pour chaque modèle, sur son groupe de translatés $\mathcal A$, des majorants $v_i$ tels que

$$
\frac1{|\mathcal A|}\sum_{i\in\mathcal A} v_i\le 2m^2 b x^\varepsilon.
$$

Ici $m$ est le paramètre du modèle. Il n’est pas nécessairement égal au nombre de tests. Le choix existentiel du réseau de base, des facteurs de cadre et des tests peut varier d’un translaté à l’autre. Ce choix n’impose aucune identification avec un réseau particulier de la preuve longue.

Le lemme `division_of_rows` utilise cette moyenne avec `DivisionSansComparaison` et la compatibilité des modifications. Le théorème `rh_of_rows` garde les autres entrées de la [réduction conditionnelle](REDUCTION-CONDITIONNELLE.md), dont les quatorze autres champs, le contexte, les choix, les deux hypothèses de mesure et `Available`.

Pour appliquer cette voie, il reste notamment à réaliser `Rows` sur les réseaux effectivement fournis par les données initiales, à produire les tests et à fermer l’estimation moyenne sans réintroduire la comparaison à remplacer. La [section 5 sur les témoins locaux](H9-combinaisons.md#5-raccord-avec-les-données-de-la-preuve-longue-sur-papier) propose le raccord sur papier. Le calcul actuel n’établit pas à lui seul ces entrées ni les autres hypothèses de H3 et H4.

Le [journal de contrôle](CONTROLE-LIGNES.md) décrit les vérifications et les limites de l’[audit](AuditLignes.lean). Le parcours vers la conclusion utilise `rows_envelope`. Le cas uniforme et les deux lemmes sur les cinq majorations sont vérifiés séparément. Il n’y a ici ni conclusion inconditionnelle sur les zéros ni revendication de priorité.
