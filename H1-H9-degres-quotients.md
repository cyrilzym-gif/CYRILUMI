# H1 et H9 — Du rang des images aux degrés des quotients

**CYRILUMI · 25 décembre 2026 · Deux résultats conditionnels sur les réseaux**

Cyril Szymanski avec ChatGPT et Codex. Cette note formalise le passage géométrique de la [compensation](H1-H3-H9-compensation.md) et transpose le [critère du plafond](H3-H9-plafond.md) aux données `D7`. Les notions de réseau hermitien, les projecteurs et les identités de reconstruction sont ceux du [développement d’Alpöge et Claude, version ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). On utilise notamment [la reconstruction dans chaque bloc](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/AllPartsTransfer.lean#L61-L81).

Deux questions sont distinctes. Quelle marge la comparaison entre les niveaux fournit-elle ? Comment reconnaître sur un réseau donné si une marge admissible couvre le déficit ? La première partie donne une borne suffisante sous des hypothèses de représentation. La seconde donne un test nécessaire et suffisant pour la condition numérique de compensation.

## 1. Transport dans le sens de la base vers les lignes

Soient $A\subset V$ et $L\subset W$ des réseaux pleins de rangs réels $d_0,d_1>0$. Les pentes sont normalisées par $2\lambda+g_K$. Pour un réseau $M$, notons $\mu_M$ leur moyenne, $E_M(t)$ la moyenne des $(2\lambda+g_K-t)_+$ et $D_M(t)$ le nombre de pentes strictement inférieures à $t$. Les moyennes portent sur le rang total.

Considérons des applications $f_j:V\to W$ intégrales sur les deux réseaux et de hauteur au plus $H$. Supposons que $N$ combinaisons linéaires sur le corps de nombres de ces applications aient des images engendrant $W$. Alors

$$
D_L(t-H)\le N D_A(t).
$$

Pour le voir, étendons au corps les crans de Harder–Narasimhan de seuils $t$ et $t-H$, et notons-les $P$ et $Q$. Chaque carte simple envoie $P$ dans $Q$ par le [lemme sur les images](CyrilumiImage.lean). Cette inclusion passe aux combinaisons. Les $N$ applications induisent donc une surjection $(V/P)^N\to W/Q$. La comparaison des dimensions donne l’inégalité après multiplication par le degré du corps. **Il suffit de borner les hauteurs des cartes simples.**

Dans le cadre d’une représentation unitaire commune, on utilise deux projecteurs de caractère pour des sous-groupes d’ordres $h_0,h_1$. Les identifications de niveaux ont des facteurs métriques $h_0,h_1$ sur les normes au carré. Le réseau ambiant est stable, contient l’image de $A$ et vérifie l’inclusion suivante au second niveau. Un entier $r>0$ envoie par multiplication l’intersection du réseau ambiant avec le sous-espace cible dans l’image de $L$. Les cartes simples sont les applications induites par $r h_1 p_1\rho(g)$, de hauteur au plus

$$
H=\log(h_0h_1r^2).
$$

Les hypothèses de reconstruction `IsGood`, `M1` et `eGood = id`, ainsi que $n_s\le N$ dans chaque bloc, permettent de construire les $N$ combinaisons. On utilise dans chaque bloc les cartes données par la reconstruction, puis on regroupe dans une même combinaison les cartes de même indice. Les blocs de multiplicité nulle n’exigent aucune direction supplémentaire.

Si $\beta\ge0$, $N d_0\le(1+\beta)d_1$ et $t-\mu_A\le Q_0$, le résultat sur les pentes donne

$$
\boxed{\mu_{L^\vee}+E_L(t-H)
\le \mu_{A^\vee}+H+\beta Q_0+(1+\beta)E_A(t).}
$$

Le terme $E_L(t-H)$ est celui que l’on peut garder dans le passage au niveau supérieur. Cette implication utilise uniquement les cartes dans le sens aller. La comparaison des rangs totaux et le contrôle de $E_A(t)$ restent des entrées du théorème `index_credit`.

## 2. Un test exact de degré au plafond

Fixons la donnée de lignes $L$ d’un translaté. Le rang réel est $n>0$, le degré est celui de la réalisation euclidienne et $g=g_K$ est la constante de normalisation. On a $\mu_{L^\vee}=-2\deg(L)/n-g$.

Conservons $B=\mathrm{Ga}-\mathrm{Main}-K_0-\mathrm{MLo}$ et la portée $R>0$ de la [note sur le plafond](H3-H9-plafond.md). Les mots imposent des limites $L_u$ et $S=\min_u L_u$ est atteint. Écrivons $Z(p)$ pour le coût du quotient dual au seuil $B+p-R$. Le [passage au réseau initial](H9-primal.md) donne, en posant $a_p=(R-B-p-g)/2$,

$$
Z(p)=\frac{2}{n}\left(\deg(P_p)-a_p\operatorname{rk}P_p\right),\qquad
P_p=\operatorname{HN}_L(a_p).
$$

**Proposition.** Il existe un montant $p\ge\mu_{L^\vee}$ tel que $p\le L_u$ pour tout mot $u$ et $\mu_{L^\vee}+Z(p)\le p$ si et seulement si, pour tout sous-réseau saturé $P\subseteq L$ de rang $k$,

$$
2\bigl(\deg(P)-\deg(L)\bigr)
\le (R-B)k+(S+g)(n-k).
\tag{1}
$$

Il suffit de vérifier (1) au seul cran $P_S$. On peut aussi écrire la même condition sur les quotients $Q=L/P$,

$$
2\deg(Q)+(S+g)\operatorname{rk}Q+(R-B)k\ge0.
\tag{2}
$$

**Démonstration.** Pour un $p$ fixé, multiplier le test $\mu_{L^\vee}+Z(p)\le p$ par $n$ donne (1) avec $S$ remplacé par $p$ et $P=P_p$. Or $P_p$ maximise $\deg(P)-a_p\operatorname{rk}P$ parmi tous les sous-réseaux. On obtient donc l’inégalité pour chaque $P$. Comme $n-k\ge0$, augmenter $p$ jusqu’à $S$ conserve toutes ces inégalités. Réciproquement, (1) au cran $P_S$ donne le test au montant $S$, et $Z(S)\ge0$ implique $S\ge\mu_{L^\vee}$. Pour un sous-réseau saturé, l’additivité du rang et du degré donne (2).

**Deux vérifications immédiates.** Pour $P=0$, (1) impose $\mu_{L^\vee}\le S$. Pour $P=L$, elle impose $B\le R$. Ces deux inégalités seules peuvent être insuffisantes. Avec des pentes normalisées $(-3,3)$, $S=1$ et $R-B=1$, elles sont satisfaites. Le déficit moyen du réseau initial au seuil $R-B-S=0$ vaut pourtant $3/2>1$. Cet exemple concerne un profil de deux pentes.

## 3. Ce que les deux calculs permettent de combiner

Si le réseau de lignes du premier calcul est bien celui du second, le prix $p$ peut être choisi dès que

$$
\mu_{A^\vee}+H+\beta Q_0+(1+\beta)E_A(t)\le p\le S,
\qquad B+p-R\le H-t.
$$

En effet, $Z(p)=E_L(R-B-p)\le E_L(t-H)$ par monotonie. Les deux conditions sont suffisantes. La dernière reste à obtenir avec les paramètres arithmétiques appropriés. L’identification de deux moyennes ne suffit pas pour identifier deux excès.

La proposition de la section 2 ne traite que le paiement du déficit. L’application à H3 et H9 demande encore le plancher renforcé de H4, les comparaisons spectrales et des estimations uniformes dans les familles. Aucune conclusion inconditionnelle sur l’hypothèse de Riemann ne résulte de ces équivalences.

## 4. Fichiers et vérification

| Module | Résultat utilisé |
|---|---|
| [CyrilumiProfils.lean](CyrilumiProfils.lean) | Normalisation des listes de pentes réelles, moyenne du dual, identification du coût et transfert de rang |
| [CyrilumiCouvre.lean](CyrilumiCouvre.lean) | Génération de l’espace cible par les images des combinaisons |
| [CyrilumiCodim.lean](CyrilumiCodim.lean) | Surjection sur les quotients et comparaison des codimensions |
| [CyrilumiAller.lean](CyrilumiAller.lean) | Cartes intégrales et inégalité de la section 1 |
| [CyrilumiPlafondLignes.lean](CyrilumiPlafondLignes.lean) | Coupure canonique, sous-réseaux saturés, quotients et équivalence de la section 2 |

Avec Lean 4.33.1 et les dépendances compilées de la preuve longue, placer le répertoire courant dans `LEAN_PATH`. Compiler d’abord les modules locaux importés, dont [CyrilumiAires](CyrilumiAires.lean), [CyrilumiCompensation](CyrilumiCompensation.lean), [CyrilumiSeparation](CyrilumiSeparation.lean), [CyrilumiCombinaisons](CyrilumiCombinaisons.lean) et [CyrilumiIndice](CyrilumiIndice.lean). Compiler ensuite les cinq modules du tableau dans l’ordre indiqué. Pour chacun, remplacer le nom dans les commandes suivantes.

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPlafondLignes.olean CyrilumiPlafondLignes.lean
leanchecker --verbose CyrilumiPlafondLignes
```

Les cinq compilations et les cinq relectures des déclarations locales se terminent avec le code 0. Les contrôles d’axiomes ne signalent que `propext`, `Classical.choice` et `Quot.sound`. Les dépendances importées sont chargées sous forme compilée. Ce contrôle local ne vaut pas validation externe.
