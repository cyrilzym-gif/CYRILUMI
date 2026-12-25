# H9 — Compter les coordonnées après le passage au cran

**CYRILUMI · 25 décembre 2026 · Résultat conditionnel**

Cyril Szymanski avec ChatGPT et Codex. Nous utilisons les définitions et des résultats de la formalisation d’Alpöge et Claude, version `ab0b7522`. Les liens ci-dessous renvoient à cette version. Le résultat porte sur un passage entre deux niveaux. La validité de toutes ses entrées pour les familles visées reste à établir.

## 1. Ce qui change

Pour un réseau hermitien $R$ sur un corps de nombres totalement complexe $K$, notons $P_R(T)$ la **somme réelle** des excès positifs des pentes normalisées au-dessus du seuil $T$, avec les multiplicités réelles. C’est `positiveTotal` dans [CyrilumiAires.lean](CyrilumiAires.lean). La convention du [critère commun](H1-H9-critere.md) divise cette somme par $[K:\mathbb Q]$, ce qui laisse la comparaison inchangée.

Sous les conditions détaillées ci-dessous, pour les réseaux de lignes $R_1$ et $R_0$, nous obtenons pour tout $T$ la comparaison

$$
\boxed{P_{R_1}\big(T+\log(h_0h_1)\big)\le N P_{R_0}(T).}
$$

Ici $h_i$ est l’ordre du sous-groupe du niveau $i$ dans un groupe fini $\Gamma$ d’ordre $G$. On peut prendre $N=\max_s n_s$ si la liste des blocs est non vide, ou toute borne supérieure entière des $n_s$. On garde le même facteur $N$ que dans la [note précédente, section 4](H9-prix.md). Les hypothèses portent désormais sur la réalisation en représentations et sur les moyennes locales. Les seules inclusions entre réseaux de la note précédente ne suffisent pas à notre argument.

| Données disponibles | Décalage suffisant | Coefficient sur les sommes |
|---|---:|---:|
| Ancienne construction par blocs avec intégralité par $G^3$ | $10\log G$ | $N$ |
| Ancienne construction avec intégralité par $G$ | $6\log G$ | $N$ |
| Moyennes locales et représentations des sections 3 et 4 | $\log(h_0h_1)\le 2\log G$ | $N$ |
| Mêmes données avec $h_0h_1\le G$ | au plus $\log G$ | $N$ |

La quantité à comparer est un **décalage de seuil**. Une division par cinq du décalage disponible ne signifie pas une division par cinq de l’erreur finale. L’intérêt est de garder le contrôle du nombre de coordonnées lorsque le coût de base est positif.

## 2. Deux familles d’applications ont des rôles différents

Soient $A\subset V$ et $B\subset W$ les deux réseaux. Supposons que des applications $f_g$ envoient $A$ dans $B$ et aient chacune hauteur au plus $t$. Avec la convention des normes au carré, [le lemme sur les images](CyrilumiImage.lean) envoie le cran réel de $A$ au seuil $a+t/2$ dans celui de $B$ au seuil $a$. Cela vaut pour tout $g$ et aussi pour une application nulle.

Prenons maintenant les espaces vectoriels sur $K$ engendrés par ces deux crans. **Toute combinaison linéaire des $f_g$ envoie le premier espace dans le second.** Supposons que $N$ de ces combinaisons $F_j$ aient un noyau commun nul sur l’espace engendré par $A$. Leur produit injecte donc le premier espace dans $N$ copies du second. Le rang réel suit en multipliant les dimensions par le même degré du corps. Le comptage des pentes puis son intégration donnent

$$
P_A(T+t)\le N P_B(T).
$$

On ne demande aux $F_j$ aucune borne de hauteur. On ne demande pas davantage qu’ils envoient $A$ dans $B$. Cet ordre des opérations permet d’utiliser les projecteurs centraux avec leurs dénominateurs. Voir `step_span_rank`, `count_span` et `transport_span` dans [CyrilumiCombinaisons.lean](CyrilumiCombinaisons.lean).

## 3. Construire les applications simples

Les deux espaces s’injectent par $J_1,J_0$ dans un espace commun $Z$ muni de la représentation unitaire $\rho$. Les projecteurs de caractère sont $p_1,p_0$. L’image de $J_1$ est contenue dans celle de $p_1$, et celle de $p_0$ dans celle de $J_0$. Les [définitions des projecteurs](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/TransferStatement.lean#L19-L36) fixent la normalisation.

On définit $f_g$ par l’identité

$$
J_0 f_g(x)=h_0 p_0\rho(g)J_1x.
$$

L’existence linéaire vient de l’inclusion des images et d’un inverse à gauche de $J_0$. L’injectivité de $J_0$ impose l’unicité.

### Intégralité

À chaque place finie $w$, notons $D_w$ les dénominateurs admis et $M_w,L_w$ les ensembles locaux du niveau principal et du niveau de base. On utilise les trois propriétés suivantes.

1. Pour $x\in R_1$ et tout $g$, il existe $d\in D_w$ tel que $d\,\rho(g)J_1x\in M_w$.
2. Pour $z\in M_w$, il existe $y\in L_w$ tel que $J_0y=h_0p_0z$.
3. Si pour tout $w$ il existe $d\in D_w$ avec $d\,y\in L_w$, alors $y\in R_0$.

Avec $z=d\,\rho(g)J_1x$, la deuxième propriété donne $J_0y=J_0(d\,f_g(x))$. L’injectivité puis la troisième propriété donnent $f_g(x)\in R_0$. Le dénominateur peut varier avec la place. Il n’y a aucune division par $h_0$ dans un réseau local.

### Hauteur

Aux places infinies, supposons $\|J_i x\|_Z^2=h_i\|x\|_i^2$ et $\|p_0\rho(g)\|_{\rm op}\le1$. On obtient

$$
h_0\|f_g(x)\|_0^2=h_0^2\|p_0\rho(g)J_1x\|_Z^2
\le h_0^2h_1\|x\|_1^2.
$$

Le [lemme de passage des points à la norme d’opérateur](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalRingCardinality/Lemmas.lean#L1352-L1359) donne la borne $h_0h_1$ sur le carré de cette norme à chaque place. La [hauteur](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/HarderNarasimhan/StatementPl.lean#L55-L62) est donc au plus $\log(h_0h_1)$. Le cas nul est traité dans `height_column`. Les deux étapes de cette section sont formalisées dans [CyrilumiRecollement.lean](CyrilumiRecollement.lean).

## 4. Pourquoi $N$ coordonnées suffisent

Le raisonnement utilise les [quatre propriétés de représentation](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/AllPartsTransfer.lean#L39-L94) `IdemE`, `IdemP`, `Core` et `Metric`. On suppose la famille de représentations `IsGood`, la multiplicité un au niveau de base `M1` et $\sum_s e_s=1$ sur $Z$. Ici $e_s$ est le projecteur central du bloc $s$ et $n_s$ la dimension de l’image de $p_1$ dans la représentation irréductible correspondante.

Pour chaque $s$, `Core` fournit des translations $\delta_{s,i}$ avec $0\le i<n_s$. Sur le sous-espace fixé par $p_1e_s$, les applications $p_0\rho(\delta_{s,i})$ ont un noyau commun nul. Cela découle de l’identité de reconstruction utilisée dans [`Tr.inj_y`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/MemSpanOfSmulMem.lean#L103-L105) et [`tr_of_core`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/MemSpanOfSmulMem.lean#L162-L185).

Complétons chaque liste à longueur $N$ par l’élément neutre, et écrivons $d_{s,j}$ pour la liste complétée. Pour chaque indice $j$, on forme une seule combinaison $F_j$ caractérisée par

$$
J_0 F_j(x)=h_0\sum_s p_0\rho(d_{s,j})e_sJ_1x.
$$

En effet, en écrivant $e_s=\sum_g a_{s,g}\rho(g)$, on prend $F_j=\sum_{s,g}a_{s,g}f_{d_{s,j}g}$. Si les $F_j(x)$ sont tous nuls, on applique $e_s$ à chaque égalité. Les projecteurs commutent avec les translations et $p_0$. Leurs produits entre blocs distincts sont nuls. Il reste $p_0\rho(\delta_{s,i})e_sJ_1x=0$ pour chaque véritable indice $i$. Or $p_1e_s$ fixe $e_sJ_1x$. La reconstruction donne donc $e_sJ_1x=0$ pour tout $s$, puis $J_1x=0$, d’où $x=0$ par injectivité.

Cette séparation n’utilise aucune comparaison de normes entre blocs. Le remplissage par l’élément neutre ne crée aucune condition sur les indices manquants. Voir [CyrilumiSeparation.lean](CyrilumiSeparation.lean).


## 5. Raccord avec les données de la preuve longue, sur papier

Les [données des niveaux](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/InBlock.lean#L71-L104) donnent $J_i$, $h_i$, les matrices des projecteurs et le réseau principal. La construction [`passage_of_steps`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/CutPassage3SOfSteps.lean#L57-L94) identifie les opérateurs matriciels aux projecteurs des représentations. Elle réunit la multiplicité un, la somme des projecteurs, la stabilité et l’unitarité sous ses propres hypothèses. Les propriétés [`EmbAt`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/GlobalTheory/DivPassage.lean#L70-L78) et [`majAt_scaleFrame`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L160-L166) donnent les normes de la section 3.

Voici le point local à conserver avant de résumer les informations par `SandAt`. Dans les notations de [`mem_RRg` et `mem_RRb`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/RowGSurj.lean#L19-L31), fixons $t=\mu(w)$. Prenons pour $D_w$ l’image dans $K$ des entiers hors de l’idéal premier de $w$. Prenons pour $M_w$ et $L_w$ les images des réseaux locaux du niveau principal et du niveau de base par leurs matrices de lignes $M_g(t)$ et $M_0(t)$. Ici l’indice $g$ du niveau principal n’est pas une translation.

- La [stabilité et l’inclusion](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/RowGSurj.lean#L179-L209) placent $\rho(g)J_1x$ dans le réseau principal pour $x\in R_1$. Le critère `mem_RRg` fournit la première propriété locale.
- Pour $z=M_g(t)u$, le [lemme `avg_b`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/RowGSurj.lean#L159-L166) fournit $u'$ dans le réseau local de base tel que $h_0p_0 z=M_g(t)J_tu'$. La [compatibilité `PJt`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/InBlock.lean#L111-L123) identifie ce dernier vecteur à $J_0M_0(t)u'$. C’est la deuxième propriété avec $y=M_0(t)u'$.
- La réciproque de `mem_RRb` est la troisième propriété.

Ces implications utilisent les témoins locaux et les compatibilités de `In3`. La seule inclusion $h_0(\operatorname{im}p_0\cap R_g)\subseteq J_0R_0$ ne permettrait pas d’y insérer $p_0z$ sans savoir qu’il est entier. C’est pourquoi on conserve `avg_b`.

### Quand le décalage descend à $\log G$

Supposons de plus l’identification du niveau de base au sous-groupe $U$ des matrices unitriangulaires supérieures dans un produit de groupes linéaires, et $h_1\le h_0$. L’application $(u,v)\mapsto u v^{\mathsf T}$ est injective. En effet, une égalité donne $u'^{-1}u=v'^{\mathsf T}(v^{\mathsf T})^{-1}$, matrice unitriangulaire simultanément supérieure et inférieure dans chaque facteur. Elle est donc l’identité. On obtient $h_0h_1\le h_0^2\le G$.

Pour le modèle visé, vérifier [`GrpTie.lvl0` et `idxSharp`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/RowSideTie.lean#L156-L171) ainsi que la [description de $U$](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/XiNeZeroOfIsStdGeneric.lean#L113-L122). Plus précisément, si $h_0=h_1 q$ avec $q\ge1$, cette injection donne $h_0h_1q\le G$. Ce raffinement et le raccord de cette section sont sur papier. Le calcul formel emploie la valeur exacte $\log(h_0h_1)$.

## 6. Portée du contrôle

Les trois fichiers de cette étape isolent les arguments. Le premier démontre le transport une fois les deux familles fournies. Le deuxième construit les applications simples à partir des hypothèses locales et borne leur hauteur sous les hypothèses métriques. Le troisième construit les combinaisons séparantes en utilisant les hypothèses de représentation indiquées à la section 4.

Pour reproduire ce contrôle, compiler les trois fichiers avec Lean 4.33.1 et leurs imports, puis lancer `leanchecker --verbose` suivi du nom de chaque module. Les dépendances comprennent les calculs publics antérieurs de CYRILUMI et les modules d’Alpöge et Claude. Voici les relevés d’axiomes de cette étape.

```text
CyrilumiCombinaisons
'Cyrilumi.QuotientHN.span_ev' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.QuotientHN.rank_in_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.QuotientHN.step_span_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.QuotientHN.count_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.QuotientHN.transport_span' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiRecollement
'Cyrilumi.Blocs.descend' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.sq_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.height_simple' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiSeparation
'Cyrilumi.Blocs.slice_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Le contrôle de ces implications ne fournit pas les familles arithmétiques, les tests au niveau de base ni leur estimation moyenne. Il ne démontre pas l’hypothèse de Riemann. Aucune priorité sur ces arguments n’est revendiquée.
