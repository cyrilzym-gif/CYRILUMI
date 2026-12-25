# H1 et H9 — Quelle marge reste-t-il au seuil d'arrivée ?

**CYRILUMI · 25 décembre 2026 · Résultat conditionnel**

Projet de Cyril Szymanski. Calculs, code Lean et rédaction réalisés avec ChatGPT et Codex. Cette note prolonge le [critère commun](H1-H9-critere.md) et le [calcul de la grille](H9-base.md). Elle distingue la somme des dépassements à un point donné de la moyenne sur plusieurs translatés.

**Résultat principal pour H9.** Écrivons $B=H-m_\kappa$, avec $m_\kappa$ la moyenne des logarithmes des facteurs du cadre. Soient $E_0$ et $E_1$ les excès normalisés aux deux niveaux. Pour $b\ge1$, sous les conditions de transport ci-dessous, on a

$$
E_0(B)\le\alpha,\quad 0\le\alpha\le 5b,\quad
W\ge H+h-6b+\frac65\alpha
\quad\Longrightarrow\quad
E_1(W-m_\kappa)\le 6b.
$$

La hauteur maximale des cartes de retour vers la base est notée $h$. Dans la variante du critère commun on peut prendre $h=6L$, avec $L=\log G$ et $G$ l'ordre du groupe. Pour $\alpha=0$, la condition sur le nombre de cartes disparaît. On peut alors descendre jusqu'à $W=H+h-6b$ pour **ce terme seul**. C'est une borne sur une moyenne de dépassements. Elle n'affirme pas que chaque pente reste au-dessous du seuil réduit.

## 1. Transport et déplacement du seuil

Le niveau 1 est le réseau de lignes de `D7` muni de la plénitude `D.RRFull`. Supposons données $N$ applications linéaires intégrales du niveau 1 vers le niveau 0, conjointement injectives sur l'espace engendré par le réseau. On les suppose de hauteur au plus $h$ dans la convention du logarithme de la norme au carré. Soient $S,r$ les rangs réels des deux réseaux, respectivement, tous deux positifs pour les formules de moyenne.

Par [transport des rangs et intégration](H9-images.md) puis par [dualité](H9-primal.md),

$$
D(H+h)\le\frac{Nr}{S} E_0(B),
\qquad D(W)=\operatorname{quotientCost}(D_7,m_\kappa,W)=E_1(W-m_\kappa).
$$

Si $5Nr\le6S$, le membre de droite est au plus $6\alpha/5$. Si l'excès de base est nul, on a directement $D(H+h)\le0$, quel que soit $N$.

Chaque fonction $T\mapsto(x-T)_+$ est décroissante et 1-lipschitzienne. La moyenne possède ces deux propriétés. Pour $u\ge0$ et $T-u\le W$, on obtient $D(W)\le D(T)+u$. Choisir $T=H+h$ et $u=6b-6\alpha/5$ donne la conclusion. Le faire **après** le transport évite de multiplier la perte de déplacement par le rapport des rangs.

| Excès de base garanti | Seuil suffisant pour le terme H9 |
|---|---|
| $0$ | $H+h-6b$ |
| $5b/2$ | $H+h-3b$ |
| $5b$ | $H+h$ |

L'inégalité de déplacement est exacte pour un profil dont toutes les pentes coïncident avec le seuil initial. Cela ne démontre aucune optimalité pour la famille arithmétique.

## 2. Exploiter les bornes de taille sans perdre le facteur 256

Notons $F=f\,r_{\rm arith}$, à distinguer du rang réel $r$. Supposons

$$
b\ge1,\quad k\ge2,\quad 0\le72F\le b^6,\quad
g_*=\min(g_0,g_1)\ge(kb)^8,\quad \delta=8F/g_*.
$$

Alors $2304\delta b^2\le1$ puisque $256\cdot72 F b^2\le(2b)^8\le g_*$. En particulier $11\delta\le1$. Si les multiplicités $n_s$ sont entre $(1-\delta)p$ et $(1+\delta)p$, avec $p>0$, et si $S=\sum n_s r_s$, $r=\sum r_s$, $N=\max n_s$, on obtient $5Nr\le6S$. Ces hypothèses de rang servent pour le cas non nul. Il suffit que les rangs satisfassent les deux inégalités de `rank_ratio`.

Dans la preuve longue, les conditions correspondantes se lisent dans [SizeG](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/ElevenLe.lean#L123-L125), [la définition de δ](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean#L36-L48), [la majoration de Q et le calcul de taille](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean#L280-L324) et [l'application en famille](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean#L1905-L1953). Il faut conserver l'hypothèse $k\ge2$ à la ligne 308 pour obtenir le facteur $2^8$.

## 3. H1 au même point de base

Sous les hypothèses géométriques de la variante à $6L$ du [critère commun](H1-H9-critere.md), écrivons $m,n$ pour les moyennes des blocs avant et après repondération et $\mu_0,\mu_1$ pour les moyennes des réseaux de comparaison. Il faut disposer de

$$
\mu_0\le m+3L,\quad n\le\mu_1+3L,\quad
\sum_s(d_s-(B+L)r_s)_+\le r\alpha,\quad
\max(0,B-\mu_0+4L)\le Q\le3b^2.
$$

Les degrés et les rangs sont pris dans la même normalisation. Le déplacement à $m$ donne un excès moyen des blocs au plus $Q+\alpha$. Le [transfert des moyennes](H1-transfert.md) et le calcul précédent donnent

$$
3\delta(Q+\alpha)\le 3\delta(3b^2+5b)\le24\delta b^2\le1/96,
\qquad
-\mu_1\le-\mu_0+6L+1/96.
$$

Cette déduction reste valable pour $L=0$. Elle exige une borne ponctuelle sur $\alpha$ et sur $Q$. Les données de H9 seules ne fournissent pas toute l'entrée de H1. Voir [l'emploi de la comparaison dans la divisibilité](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean#L211-L245).

## 4. Portée du calcul

Pour $\alpha=0$ et $h=6L$, la valeur locale suffisante pour H9 est $H+6L-6b$. La [borne initiale](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/FunTop.lean#L82-L94) emploie $H+14L$ pour un contrôle uniforme. La différence $8L+6b$ compare deux conditions de force différente.

Si les quatre autres termes ont un majorant commun $W_4$, prendre $W=\max(W_4,H+h-6b+6\alpha/5)$. Il faut encore $10W\le R$ et les hypothèses de [l'estimation avec reste](H9-depassements.md). Voir [les cinq composantes initiales](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/SlopeExcess/HeightBoundOfComponentBounds.lean#L80-L134). Un autre terme peut imposer le seuil global. Aucun changement de l'exposant final n'est établi.

Le [cas de base](H9-base.md) permet $\alpha=0$ en reprenant les entrées uniformes fortes. Une preuve avec coûts réellement non uniformes sur la famille, l'assemblage sans recours implicite à `fun0`, puis la vérification jusqu'à la conclusion analytique restent à faire. Cette note ne démontre pas l'hypothèse de Riemann.

## 5. Contrôles Lean

- [CyrilumiFenetre.lean](CyrilumiFenetre.lean) vérifie `shift_positive`, `small_delta`, `margin96`, le rapport des rangs, le budget et `mean96`. Ce dernier travaille sur une liste de blocs et prend les comparaisons de degrés en hypothèses.
- [CyrilumiSeuil.lean](CyrilumiSeuil.lean) vérifie `quotient_shift`, `window_of_cost`, `window_maps` et `window_zero` directement sur `quotientCost`. Les cartes avec leurs propriétés sont des paramètres. Les lemmes de quotient traitent aussi le rang nul avec la convention de division de Lean.

Sur la copie locale, les deux modules ont compilé et ont été relus par `leanchecker`. Les onze contrôles d'axiomes montrent seulement `propext`, `Classical.choice` et `Quot.sound`. La relecture porte sur ces modules et s'appuie sur les dépendances chargées. Elle ne constitue pas un contrôle indépendant de la bibliothèque amont.

Avec Lean 4.33.1, [les dépendances du guide](RECHERCHE-2026-12-25.md), `CyrilumiCommun` et `CyrilumiBase` compilés, exécuter dans l'ordre suivant.

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiFenetre.olean CyrilumiFenetre.lean
leanchecker --verbose CyrilumiFenetre
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiSeuil.olean CyrilumiSeuil.lean
leanchecker --verbose CyrilumiSeuil
```
