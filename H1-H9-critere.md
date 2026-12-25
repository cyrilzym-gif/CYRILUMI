# H1 et H9 — Une condition commune au niveau de base

**CYRILUMI · 25 décembre 2026 · Note de recherche**

Projet de Cyril Szymanski. Recherche, rédaction et calculs Lean réalisés avec ChatGPT et Codex. Cette note relie le [transfert des moyennes](H1-transfert.md) et le [calcul sur le réseau de lignes](H9-primal.md). Elle donne un critère suffisant conditionnel. Elle ne contient pas une démonstration de l’hypothèse de Riemann.

**Idée.** Aux deux étapes, on peut mesurer le coût des grandes pentes sur le même réseau de base. Si ce coût moyen est $E$, le coût de la cible est au plus $2E$ après translation du seuil. Pour le transfert de moyenne, le surcoût est au plus $3\delta E$. Ces deux usages ont des exigences différentes sur les paramètres.

## Degré positif à un seuil

Sur un corps de nombres totalement complexe fixé, soit $g$ la constante de normalisation de la note sur le réseau de lignes. Pour un réseau hermitien $M$, notons $r(M)$ son rang sur le corps, $d(M)$ le rang réel et

$$
\Delta(M)=\frac{2\deg_{\mathbb R} M+g\,d(M)}{[K:\mathbb Q]},\quad
\mu(M)=\frac{\Delta(M)}{r(M)}\quad (r(M)>0).
$$

Ainsi $d(M)=[K:\mathbb Q]r(M)$. Pour tout seuil $T$, posons

$$
P_M(T)=\max_{J\subseteq M}\bigl(\Delta(J)-T r(J)\bigr),\qquad
E_M(T)=P_M(T)/r(M)\quad(r(M)>0).
$$

On autorise $J=0$. Le maximum est atteint au cran de Harder–Narasimhan de seuil réel $(T-g)/2$. Cette formule ne nécessite aucune borne sur la pente maximale.

Deux propriétés serviront. Une injection intégrale dont la norme à chaque place infinie est au plus $c>0$ donne $P_M(T+2\log c)\le P_{M'}(T)$, où $M'$ est son but. En effet, sur un sous-réseau de rang réel $d'$, le covolume de l’image est au plus $c^{d'}$ fois le covolume initial. Le rang est conservé. En prenant les degrés puis le maximum, on obtient l’inégalité.

Ensuite, $P$ s’additionne sur les sommes orthogonales. Un sous-réseau de $M\perp N$ se décompose en une suite exacte avec son intersection avec $M$ et sa projection dans $N$. La projection sur $N$ est contractante pour la métrique quotient. Son image a donc un degré au moins égal à celui du quotient. L’additivité des degrés pour cette suite avec la métrique quotient donne la majoration voulue. La somme des deux crans maximisants réalise l’égalité.

Ces principes appartiennent à la théorie des pentes. Voir [Huayi Chen, *Positive degree and arithmetic bigness*, §2.5, proposition 2.2 et §3](https://webusers.imj-prg.fr/~huayi.chen/Recherche/volume.pdf#page=6). Le facteur deux ci-dessus provient des conventions utilisées ici. La note étudie l’application aux cartes et constantes de ces deux niveaux, sans revendiquer de priorité.

## Hypothèses géométriques et numériques

Soient $C,A$ les réseaux ambiants aux niveaux de base et d’arrivée. Soient $R_0,R_1$ les réseaux servant aux comparaisons, avec

$$
h_0 C\subseteq R_0\subseteq C,\qquad h_1 A\subseteq R_1\subseteq A,\qquad 1\le h_i\le G .
$$

Les $h_i,G$ sont des entiers. Sur $R_i$ on utilise la **norme divisée par** $\sqrt{h_i}$. Posons $L=\log G$, $\Lambda\ge L$, $\mu_i=\mu(R_i)$. Considérons deux familles finies de sous-réseaux $U_s\subseteq C$ et $B_s\subseteq A$, chacune orthogonale deux à deux. On suppose

- $GA\subseteq\bigoplus_s B_s$.
- Les cartes linéaires $x_{s,j}$ pour $1\le j\le n_s$ sont de norme au plus un à chaque place. Elles vérifient $G^3 x_{s,j}(B_s)\subseteq U_s$ et sont conjointement injectives sur chaque $B_s$. Les multiplicités vérifient $n_s^2\le G$.
- Avec $r_s=r(U_s)$, $d_s=\Delta(U_s)$, les rangs vérifient $r=r(C)=\sum_s r_s>0$ et $S=r(A)=\sum_s n_s r_s>0$. On a $0\le\delta\le1/3$, $p>0$ et $(1-\delta)p\le n_s\le(1+\delta)p$.

On demande aussi les **deux comparaisons de degré** des niveaux, indépendamment des hypothèses sur les cartes. En notant $m=\sum_s d_s/r$ et $n=\sum_s n_s d_s/S$, elles s’écrivent

$$
\mu_0\le m+3L,\qquad n\le\mu_1+\frac{19}{2}L.
$$

Ces comparaisons sont les conséquences utilisées de `Deg0`, `Deg1` et `LevelCompare`. Les cartes orientées vers la base ne fournissent pas, à elles seules, une borne inférieure sur le degré du niveau d’arrivée.

## Proposition

Fixons un seuil $B$ et posons $E=E_{R_0}(B)$. Supposons que $Q$ soit un nombre réel tel que

$$
Q\ge \max(0,B-\mu_0+4L),\qquad 3\delta Q\le1 .
$$

Sous les conditions

$$
E\le 3b,\qquad 6\delta E\le31\Lambda,
$$

on obtient simultanément

$$
\boxed{-\mu_1\le-\mu_0+1+28\Lambda},\qquad
\boxed{E_{R_1}(B+21L/2)\le6b}.
$$

### Preuve du deuxième encadrement

Écrivons $N=\max_s n_s$. Construisons une injection $R_1\longrightarrow R_0^{\perp N}$.

1. L’inclusion dans $A$ coûte un facteur $\sqrt{h_1}$ sur les normes. Multiplier par $G$ donne un vecteur de la somme orthogonale des $B_s$.
2. Sur $B_s$, appliquer en colonne les $G^3 x_{s,j}$. Le facteur est au plus $G^3\sqrt{n_s}$. Compléter chaque colonne par des zéros pour obtenir $N$ coordonnées. Pour une même coordonnée, les images dans les $U_s$ sont orthogonales. La somme des images est donc injective sur la somme des blocs et le facteur global de cette étape est au plus $G^3\sqrt N$.
3. Multiplier chaque coordonnée de $C$ par $h_0$ pour arriver dans $R_0$. Le facteur est $\sqrt{h_0}$ après changement de norme.

La norme au carré est donc au plus $h_0 h_1 G^8 N\le G^{21/2}$. Les deux propriétés du degré positif donnent, pour $D=E_{R_1}(B+21L/2)$,

$$
S D\le N r E,\qquad \frac{N r}{S}\le\frac{1+\delta}{1-\delta}\le 2 .
$$

D’où $D\le 2E\le6b$.

### Preuve du premier encadrement

Prenons la somme orthogonale des seuls $U_s$ avec $d_s>(B+L)r_s$. Sa multiplication par $h_0$ l’envoie dans $R_0$ avec facteur de norme $\sqrt{h_0}$. Puisque $\log h_0\le L$,

$$
\sum_s (d_s-(B+L)r_s)_+\le r E .
$$

Or $B+L-m\le B-\mu_0+4L\le Q$. Le changement de seuil donne $V_0=\sum_s(d_s-mr_s)_+/r\le E+Q$. La note sur le transfert donne alors

$$
-\mu_1\le-\mu_0+3\delta Q+3\delta E+\frac{25}2L
\le-\mu_0+1+28\Lambda .
$$

Le coefficient 31 provient de $2(28-25/2)$. C’est une marge suffisante.

### Pourquoi les comparaisons de degré sont indispensables

Pour tester les seules hypothèses géométriques, prenons $K=\mathbb Q(i)$, $G=h_0=h_1=n_1=p=1$, $\delta=\Lambda=0$, $C=R_0=U_1=\mathbb Z[i]$, $A=R_1=B_1=M\mathbb Z[i]$ avec $M\ge2$ entier. L’unique carte est l’identité sur le corps, donc une contraction qui envoie $A$ dans $C$. Au seuil $B=\mu_0$, on peut prendre $Q=E=0$. Pourtant $\mu_1=\mu_0-2\log M$. La première conclusion échoue. C’est la comparaison $n\le\mu_1+19L/2$ qui manque. Ce test ne contredit aucune hypothèse de la proposition complète.

## Variante à $6\log G$ avec les cartes dans les deux sens

La proposition admet le renforcement suivant lorsqu’on conserve davantage de données que la seule comparaison des pentes maximales. Supposons que $G x_{s,j}(B_s)\subseteq U_s$ dès la première puissance de $G$. On suppose aussi des cartes retour $y_{s,j}$ de norme au plus un avec $G y_{s,j}(U_s)\subseteq B_s$ et telles que l’application $(u_j)_j\mapsto\sum_j y_{s,j}(u_j)$ soit injective sur les copies de $U_s$. On garde le contrôle $\mu_0\le m+3L$.

Sous ces conditions, le seuil de la cible peut être abaissé de $B+21L/2$ à $B+6L$. La condition $6\delta E\le31\Lambda$ peut être remplacée par

$
3\delta E\le22\Lambda.
$

On conserve $E\le3b$ et les conditions sur $Q$. On n’a plus besoin de la borne $n_s^2\le G$ pour cette variante.

**Vers la base.** Pour chaque coordonnée $j$ allant de 1 à $N$, décomposons $Gv=\sum_s v_s$ dans les $B_s$, pour $v\in R_1$. Utilisons la carte

$
f_j(v)= h_0\sum_{s:\,j\le n_s}G x_{s,j}(v_s)\in R_0 .
$

Les $f_j$ sont conjointement injectives. En effet, l’orthogonalité des $U_s$ sépare les termes d’une même coordonnée, et l’injectivité sur chaque bloc sépare les $v_s$. À chaque place, les deux orthogonalités donnent pour **chaque** carte la borne $\lVert f_j\rVert^2\le h_0h_1G^4\le G^6$.

Pour un sous-réseau $J\subseteq R_1$, posons $J_0=J$ et $J_j=J_{j-1}\cap\ker f_j$. Ces noyaux sont saturés dans le terme précédent, et $J_N=0$. Le quotient $J_{j-1}/J_j$ muni de la métrique quotient s’injecte dans $R_0$ par $f_j$. Sa norme d’application reste au plus $G^3$, puisque $f_j$ s’annule sur le noyau. La comparaison de covolumes s’applique donc à chaque quotient. En additionnant les rangs et degrés, on trouve

$
\Delta(J)-(B+6L) r(J)\le N P_{R_0}(B).
$

Le maximum en $J$ donne $S E_{R_1}(B+6L)\le NrE$. Le facteur $N$ intervient dans la somme des degrés. Aucun facteur $\sqrt N$ ne vient augmenter la norme de chaque carte.

**Vers le niveau d’arrivée.** Les images $G y_{s,j}(U_s)$ forment une somme directe dans $A$, par l’injectivité de la somme des cartes de chaque bloc et l’orthogonalité des $B_s$. La somme a rang $S$. Le degré de chaque image est au moins $d_s-2Lr_s$. Le covolume d’une somme directe, même non orthogonale, est au plus le produit des covolumes des termes par l’inégalité de Gram. Enfin la somme est de rang plein dans $A$, donc son degré est au plus celui de $A$. Ainsi

$
\Delta(A)\ge\sum_s n_s d_s-2LS .
$

Le passage de $A$ à $R_1$ coûte au plus $L$ sur la moyenne, par l’injection $h_1 A\subseteq R_1$ avec la norme redimensionnée. Il vient $n\le\mu_1+3L$. En combinant avec $\mu_0\le m+3L$ et la borne précédente sur $V_0$,

$
-\mu_1\le-\mu_0+3\delta(Q+E)+6L\le-\mu_0+1+28\Lambda .
$

**Pourquoi examiner ces hypothèses.** Dans [AllPartsTransferOfFacts, lignes 61 à 92](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/AllPartsTransferOfFacts.lean#L61-L92), les deux intégralités par $G^3$ sont obtenues en appliquant `cube_mem` à [`smul_mem_cut`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/MemSpanOfSmulMem.lean#L187-L194). Ce dernier donne déjà le multiple par $G$. Les deux sens d’injectivité apparaissent comme `first_axis_injective` et `hyi`. Cette observation concerne les cartes de cette construction précise. L’intégralité par $G^3$ prise isolément n’implique pas l’intégralité par $G$.

### Exemple de réseaux avec un coût positif

Prenons $C=A=R_0=R_1$ égaux à la somme orthogonale de deux droites sur $\mathbb Z[i]$, de pentes normalisées $6$ et $-6$. Ces droites s’obtiennent en multipliant la norme ordinaire par $e^{-3}$ et $e^3$, respectivement. Choisissons les mêmes deux blocs aux deux niveaux, des cartes identités sur chacun, $n_s=p=h_i=1$, $G=2$, $\Lambda=b=1$, $B=0$, $\delta=1/10$ et $Q=3$. Les deux moyennes valent zéro. L’inégalité $4\log 2\le3$ résulte de la majoration de l’intégrale de $1/x$ sur $[1,2]$ par le trapèze.

On trouve $E=3$, $3\delta Q=3\delta E=9/10$ et

$
E_{R_1}(6\log 2)=3-3\log 2>0 .
$

Les deux critères moyens de la variante sont satisfaits alors que la pente maximale dépasse même le seuil d’arrivée. Cet exemple vérifie les hypothèses géométriques de la variante. Il n’est pas présenté comme une réalisation de la famille D7.

## Lien avec H9 et limite de la réduction

Si le réseau de lignes de la note précédente s’identifie isométriquement à $R_1$, et si $W-\kappa\ge B+21L/2$, la décroissance de $E_{R_1}$ et la dualité donnent le coût H9 au plus $6b$. Dans la variante renforcée, il suffit pour ce seuil de $W-\kappa\ge B+6L$. Il faut encore vérifier l’identification, les échelles et les autres entrées de la [note 1](H9-depassements.md). Le premier encadrement donne la marge de transfert intervenant dans H1. Les autres étapes de divisibilité et de contrôle des dénominateurs demeurent.

La condition commune est ponctuelle ici. La majoration $E\le3b$ peut être moyennée pour le seul résultat H9 si les paramètres de la note 1 le permettent. La condition $6\delta E\le31\Lambda$, ou $3\delta E\le22\Lambda$ dans la variante, reste ponctuelle dans le calcul H1. La difficulté arithmétique demeure de borner $E$ à la base sans réintroduire l’ancien plafond individuel. Si toutes les pentes y sont déjà au plus $B$, alors $E=0$.

## Contrôle Lean et sources

[CyrilumiCommun.lean](CyrilumiCommun.lean) vérifie la partie scalaire avec Lean 4.33.1 et le module [CyrilumiTransfert](CyrilumiTransfert.lean). Le lemme `common_budget` prend les deux inégalités géométriques `hbase` et `hgeom` ainsi que les comparaisons de degré en hypothèses. La variante `common_budget_sharp` prend la comparaison renforcée $n\le\mu_1+3L$ en hypothèse. Les arguments de covolume et la construction de l’injection ci-dessus sont donnés en texte. Leur application aux données de la famille entière n’est pas formalisée. Compiler d’abord le module de transfert puis placer le répertoire courant dans `LEAN_PATH`.

```console
lean -DmaxHeartbeats=4000000 -o CyrilumiCommun.olean CyrilumiCommun.lean
leanchecker --verbose CyrilumiCommun
```

Repères dans la preuve initiale d’Alpöge et Claude, version `ab0b7522`.

- [Orthogonalité aux deux niveaux, intégralité, cartes et rangs](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/AllPartsTransferOfFacts.lean#L43-L134).
- [Hypothèses de transfert et de comparaison des niveaux](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/BranchSandwichDivisors/StatementL.lean#L168-L211).
- [Passage des comparaisons aux pentes duales](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L163-L228).
- [Emploi du budget dans la divisibilité](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean#L211-L245).
