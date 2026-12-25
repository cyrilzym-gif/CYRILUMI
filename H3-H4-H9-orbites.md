# H3, H4 et H9 — Une seule multiplication pour la moyenne de groupe

**CYRILUMI · 25 décembre 2026 · Résultat conditionnel**

Cyril Szymanski avec ChatGPT et Codex. La théorie de représentation et les réseaux de départ sont ceux de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). La forme de la moyenne locale apparaît déjà dans [In3.avg_b](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/RowGSurj.lean#L159-L166). Nous étudions ce qu’elle permet de conserver dans la [borne sur l’excès](H1-H9-marge.md). Nous ne revendiquons pas de priorité sur la moyenne elle-même.

## 1. La différence entre les deux hypothèses

Soient $A$ et $B$ les réseaux de départ et d’arrivée, $J$ et $I$ leurs injections dans un espace de représentation de $G$, et $P$ le projecteur associé au sous-groupe $H$ et à son caractère. On note $H_0$ le sous-groupe de départ et $\Lambda=\log |G|$. Les notations $E_A(t)$ et $\mu_A$ désignent l’excès moyen au seuil $t$ et la pente moyenne du dual dans la convention du projet.

La première voie place $J(A)$ dans un réseau $M$ stable par le groupe. Pour $z=\rho(g)Jx$, l’intégralité de la moyenne donne $|H|Pz\in M\cap\operatorname{im}P$. L’inclusion $|H|(M\cap\operatorname{im}P)\subseteq I(B)$ donne alors $|H|^2Pz\in I(B)$.

La seconde voie demande directement

$$
\forall g\in G,\quad\forall x\in A,\qquad
 |H|P(\rho(g)Jx)\in I(B).
$$

Le [lemme sur les orbites](CyrilumiOrbites.lean) applique cette hypothèse aux seuls translatés nécessaires. Il ne demande aucun réseau ambiant stable dans son énoncé. Un réseau stable reste utile pour construire ces données à partir des moyennes locales. L’inclusion de la première voie ne permet pas à elle seule de diviser par $|H|$.

## 2. Estimation de hauteur et marge

Les normes au carré dans l’espace ambiant sont respectivement $|H_0|$ et $|H|$ fois les normes au carré de départ et d’arrivée. La représentation est unitaire. Pour l’application $f_g$ définie par $I f_g x=|H|P(\rho(g)Jx)$, la contraction du projecteur donne, en chaque place infinie,

$$
 |H|\,\|f_gx\|^2\le |H|^2 |H_0|\,\|x\|^2.
$$

La hauteur est donc majorée, dans la normalisation employée ici, par $L=\log(|H||H_0|)\le2\Lambda$. Le même calcul avec le second facteur $|H|$ donne $L_{\rm ancien}=\log(|H|^3|H_0|)\le4\Lambda$. La différence entre ces deux majorants est exactement $2\log |H|$, éventuellement nulle.

| Donnée disponible | Coefficient devant $Pz$ | Majorant uniforme de hauteur | Excès moyen suffisant |
|---|---:|---:|---:|
| Inclusion après passage dans le réseau stable | $\lvert H\rvert^2$ | $4\Lambda$ | $E_A(t)\le24\Lambda$ |
| Moyenne entière sur les orbites | $\lvert H\rvert$ | $2\Lambda$ | $E_A(t)\le26\Lambda$ |

Pour vérifier la dernière colonne, on garde les hypothèses de rang et de multiplicité de la [version précédente](H1-H9-marge.md). Si $0\le\delta\le1/3$, $t+\mu_A+28\Lambda\le Q$ et $3\delta Q\le1$, le coût dans la [nouvelle preuve](CyrilumiMargeOrbites.lean) vérifie

$$
\begin{aligned}
 L+3\delta(Q-28\Lambda)+(1+3\delta)E_A(t)
 &\le 2\Lambda +1-84\delta\Lambda+(1+3\delta)26\Lambda\\
 &= 1+28\Lambda-6\delta\Lambda \\
 &\le 1+28\Lambda .
\end{aligned}
$$

Le seuil d’arrivée est $t-L$. Le plafond de prix reste $\mu_A+1+28\Lambda$. **La borne de $26\Lambda$ est suffisante. Elle ne constitue ni une estimation établie de l’excès de chaque famille, ni un optimum.**

## 3. Comment obtenir la condition sur les orbites

Le [module de moyennes](CyrilumiMoyennes.lean) sépare trois étapes.

1. Pour chaque place finie, on suppose que la moyenne non divisée de chaque vecteur du réseau local ambiant a un antécédent dans le réseau local d’arrivée. L’égalité des images de $I$ et de $P$ fournit d’abord un antécédent vectoriel de $Pz$. L’injectivité de $I$ permet ensuite d’identifier ses multiples avec les antécédents locaux. On obtient $|H|Pz\in I(B)$ pour tout $z$ du réseau ambiant recollé.
2. On transporte cette inclusion et la métrique par l’isomorphisme de coordonnées $\varphi$ du réseau d’arrivée. La compatibilité de la métrique et l’égalité des réseaux restent des hypothèses.
3. Quand $J(A)\subseteq M$ et que $M$ est stable, on applique le résultat à chaque $\rho(g)Jx$. Il importe ici de pouvoir traiter tout $z\in M$, avant d’imposer une condition d’appartenance à l’image du projecteur.

Le [script de reconstruction](extraire_representations.py) produit le module des multiplicités. Il part des étiquettes admissibles et de la factorisation locale de la source. Écrivons $g_{\min}=\min(g_0,g_1)$ pour le plus petit des deux premiers du modèle. La condition

$$
 1\le q\le Q,\qquad 24frQ\le g_{\min}
$$

assure à la fois la condition de niveau et $3\delta q\le1$ pour $\delta=8fr/g_{\min}$. Les multiplicités d’arrivée sont alors comprises entre $(1-\delta)\bar n$ et $(1+\delta)\bar n$ et la multiplicité de départ vaut un. Ces conclusions utilisent le théorème de la source sur les produits locaux. Le contrôle des premiers seul ne fournit pas les étiquettes ni la factorisation.

## 4. Raccord à la division et à H4

Dans la [division sur les orbites](CyrilumiDivisionOrbites.lean), on choisit le [plafond signé](H3-H9-somme-locale.md) $B_{\rm dir}$ et $q=\max(1,t+B_{\rm dir}+28\Lambda)$. On conserve l’identification des moyennes, les six autres clauses et la comparaison $B_{\rm dir}+1+28\Lambda\le L_j$ pour **chaque** mot $j$. La conclusion fournit la division à seuil fixe. Le témoin de groupe et de représentation peut varier d’un point à l’autre.

La réduction globale impose la [condition de volume à la première signature définie](H4-signature-definie.md) et les conditions sur les orbites à une même famille. Le [journal](CONTROLE-ORBITES.md) donne les quantificateurs, les contrôles de Lean et les limites de reproduction. Pour conclure, il manque encore la construction simultanée des familles, la vérification des identités locales et des mesures, les estimations d’excès et de prix ainsi que les autres entrées arithmétiques listées dans le journal. **L’implication finale est conditionnelle.**

## 5. Variante de l’estimation de hauteur

Le [calcul avec facteurs libres](CyrilumiFacteurs.lean) isole la partie métrique. Pour un opérateur contractant $U$ et une application $f$ vérifiant $Ifx=a\,U(Jx)$, supposons qu’à toute place infinie $v$,

$$
 \|Jx\|_v^2 \le q_v\|x\|_v^2,\quad
 p_v\|y\|_v^2 \le \|Iy\|_v^2,\quad
 p_v>0,\quad a^2 q_v\le p_v N^k.
$$

Pour $N\ge1$ et $a,k,N$ entiers naturels, la hauteur est au plus $k\log N$. Avec $N=|G|$, des facteurs entiers constants $0<p\le N$, $0\le q\le N$ et $a\le p$, on peut prendre $k=2$. Si $a=r|H|$ avec $r\le p$, on peut prendre $k=4$. Ce calcul ne demande pas que $p$ et $q$ soient exactement les cardinaux des sous-groupes. Il concerne la hauteur seule. La réduction globale de la section 4 emploie toujours les identités métriques de la section 2.

## 6. Pourquoi la vérification d’intégralité est indispensable

Un exemple élémentaire sépare les deux inclusions de la section 1. Prenons le groupe des permutations de trois coordonnées, $M=\{(a,b,c)\in\mathbb Z^3:a+b+c=0\}$, $H$ engendré par la transposition des deux premières coordonnées, et $P$ la moyenne de l’identité et de cette transposition sur le plan rationnel. Avec $v=(1,1,-2)$, posons $J(A)=\mathbb Zv$ et $I(B)=2\mathbb Zv$.

Alors $M\cap\operatorname{im}P=\mathbb Zv$ et $2(M\cap\operatorname{im}P)=I(B)$. Pourtant, en échangeant les deux dernières coordonnées de $v$, on obtient $z=(1,-2,1)$, et

$$
 2Pz=(-1,-1,2)=-v\notin 2\mathbb Zv .
$$

Le critère direct échoue donc pour cette orbite. L’exemple porte seulement sur les inclusions entre réseaux. Il ne prétend pas réaliser une famille arithmétique du modèle.

## 7. Un test fini pour la condition sur les orbites

Fixons une partie finie $S$ de $G$ rencontrant chaque double classe $H d H_0$ et un ensemble fini $T$ qui engendre $A$ sur l’anneau des entiers du corps. Les deux caractères $\chi,\chi_0$ sont à valeurs dans les unités de cet anneau. On ne garde que les $d\in S$ qui vérifient

$$
 h\in H,\ k\in H_0,\ hd=dk \quad\Longrightarrow\quad \chi(h)=\chi_0(k).
$$

Le [théorème sur les générateurs](CyrilumiDoubles.lean) donne une équivalence. La condition d’intégralité de la section 1 pour tous $g,x$ équivaut aux tests

$$
 |H|P(\rho(d)Jx)\in I(B)
$$

pour les seuls couples formés d’un tel $d$ et d’un $x\in T$.

En effet, $P\rho(h)=\chi(h)P$ et $\rho(k)Jx=\chi_0(k)Jx$. Pour $g=hdk$, les deux actions se traduisent par une multiplication par une unité. Si $hd=dk$ et que les deux caractères diffèrent, le vecteur projeté en $d$ est nul. Enfin, la linéarité étend l’appartenance au réseau depuis les générateurs. Dans l’exemple de la section 6 avec $H_0=H$ et les deux caractères triviaux, il suffit de tester l’identité et la permutation des deux dernières coordonnées sur $v$. Le deuxième test échoue.

Ce critère est fini pour un point fixé. Il reste à l’établir uniformément sur les familles du problème. Il ne garantit pas une réduction stricte du nombre de tests pour tous les groupes.

Le [contre-calcul sur les six permutations](verifier_orbites.py) vérifie cet exemple et le cas où le caractère de départ change de signe sous la transposition. Pour ce deuxième cas, le générateur est $w=(1,-1,0)$. La classe de l’identité est incompatible et sa moyenne s’annule. La permutation des deux dernières coordonnées donne une somme égale à $v$.
