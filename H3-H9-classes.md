# H3 et H9 — Regrouper les termes de la moyenne avant la projection

**CYRILUMI · 25 décembre 2026 · Théorème sous hypothèses**

Cyril Szymanski avec ChatGPT et Codex. Les projecteurs et le modèle de réseaux proviennent de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). La formule des doubles classes et le regroupement des termes par stabilisateur sont classiques. Nous étudions leur effet sur le coût du [passage par les orbites](H3-H4-H9-orbites.md). Les [contrôles et la réduction complète sous hypothèses](CONTROLE-CLASSES.md) indiquent les données qui restent à construire.

## 1. Le nombre de termes utiles

Soient $G$ un groupe fini, $H_0,H$ les sous-groupes de départ et d’arrivée, $\chi_0,\chi$ leurs caractères à valeurs dans les unités de l’anneau des entiers. Pour $g\in G$, posons

$$
 C_g=H\cap g H_0g^{-1},\qquad a_g=[H:C_g],\qquad \Lambda=\log |G|.
$$

La somme d’arrivée emploie le projecteur $P$ associé à $H,\chi$. La première question est de savoir si l’on peut remplacer le multiplicateur $|H|$ par $a_g$. Comme $a_g$ divise $|H|$, la nouvelle condition d’intégralité est en général plus exigeante.

Le [calcul de l’indice](CyrilumiClasses.lean) donne

$$
 a_g |C_g|=|H|,\qquad a_g |H_0|\le |G|,\qquad
 \boxed{a_g^2 |H_0|\le |H|\,|G|}.
$$

En effet, une fois un représentant $h_q$ choisi pour chaque classe $q\in H/C_g$, l’application $(q,k)\mapsto h_q g k$ de $(H/C_g)\times H_0$ dans $G$ est injective. La dernière inégalité suit de $a_g\le |H|$.

## 2. Comment obtenir l’intégralité

Soient $A,B$ les réseaux considérés, $J,I$ leurs applications vers un espace portant une représentation $\rho$. On demande que l’image de $J$ appartienne à la composante de caractère $\chi_0$. Supposons donnés

- un espace portant une représentation $\sigma$, un sous-module entier $M$ stable par le groupe et une application linéaire équivariante $\pi$ vers l’espace de $\rho$,
- pour chaque $x\in A$, un relèvement $u\in M$ tel que $\pi u=Jx$ et $\sigma(k)u=\chi_0(k)u$ pour $k\in H_0$,
- l’inclusion $\pi(M\cap\operatorname{im}P_\sigma)\subseteq I(B)$ où $P_\sigma$ est le projecteur d’arrivée sur l’espace de départ de $\pi$.

Ces conditions s’inspirent du passage avant projection de [CxPassSand](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/CxPassSand.lean#L316-L364). Leur réalisation pour les données arithmétiques effectives reste à vérifier.

Quand $hg=gk$ implique $\chi(h)=\chi_0(k)$, les termes $\chi(h^{-1})\sigma(hg)u$ sont constants sur chaque classe $h C_g$. Le [théorème de relèvement](CyrilumiReleves.lean) établit

$$
 a_g P_\sigma\sigma(g)u =
 \sum_{q\in H/C_g}\chi(h_q^{-1})\sigma(h_qg)u\in M.
$$

L’égalité vient du regroupement dans l’espace vectoriel. L’intégralité vient de la somme de droite, dont tous les coefficients sont des unités. La troisième hypothèse et l’équivariance donnent donc $a_gP\rho(g)Jx\in I(B)$. En cas d’incompatibilité des caractères, le vecteur projeté est nul par le [lemme d’annulation](CyrilumiDoubles.lean).

La seule appartenance de $|H|P\rho(g)Jx$ à $I(B)$ ne permet pas de simplifier un facteur $|C_g|$ dans un réseau. Par exemple, pour $G=H=H_0$ d’ordre deux avec caractères et action triviaux, $A=\mathbb Z$, $B=2\mathbb Z$ et les inclusions dans $\mathbb Q$, l’ancien test vaut pour tout entier. Le nouveau échoue pour $x=1$ car $a_g=1$. Cet exemple concerne uniquement l’inclusion.

## 3. Hauteur et génération

Supposons l’injectivité de $I$ et l’égalité de son image avec celle de $P$. Les facteurs métriques pour les normes au carré sont $|H_0|$ au départ et $|H|$ à l’arrivée. Pour $I f_g x=a_g P\rho(g)Jx$, la contraction orthogonale et l’unitarité donnent à chaque place infinie

$$
 |H|\,\|f_gx\|^2\le a_g^2 |H_0|\,\|x\|^2\le |H|\,|G|\,\|x\|^2 .
$$

Le [théorème de transfert](CyrilumiTransfertClasses.lean) en déduit une hauteur au plus $\Lambda$. Les multiplicateurs dépendent de $g$. Pour l’argument de génération seulement, on emploie les applications $a_g^{-1}f_g$. Elles appartiennent à l’espace vectoriel engendré par les $f_g$. Les inclusions de réseaux et les hauteurs sont vérifiées sur les applications initiales $f_g$.

La borne uniforme antérieure était $2\Lambda$. Pour un groupe donné, le coût antérieur plus précis $\log(|H|\,|H_0|)$ peut déjà être inférieur à $\Lambda$. Les deux théorèmes conservent leur intérêt selon les données disponibles.

## 4. Effet sur la division

Avec la même convention de pente duale $\mu_A$ et d’excès moyen $E_A(t)$, on conserve $0\le\delta\le1/3$, $t+\mu_A+28\Lambda\le Q$ et $3\delta Q\le1$. Si $E_A(t)\le27\Lambda$, la [borne conjointe](CyrilumiMargeClasses.lean) devient

$$
 \Lambda+3\delta(Q-28\Lambda)+(1+3\delta)E_A(t)
 \le 1+28\Lambda-3\delta\Lambda\le 1+28\Lambda .
$$

Le [passage à la division](CyrilumiDivisionClasses.lean) garde le plafond de prix $\mu_A+1+28\Lambda$ et le seuil d’arrivée $t-\Lambda$. **La marge de $27\Lambda$ est une condition suffisante sous le nouveau test d’intégralité.** L’ancien critère avec $26\Lambda$ reste valable sous ses propres hypothèses.


## 5. Les deux premiers et les tests locaux

Dans les notations de la famille, $g_{\min}=\min(g_0,g_1)$ et $b$ désigne le paramètre d’échelle. Pour $x>x_1$, la condition de taille déjà inscrite dans la famille donne $(kb)^8\le g_{\min}$. Les rangs vérifient $f\le k$, $r\le 2k$ et $k\ge5$. Le [calcul de taille](CyrilumiTaillePremiers.lean) donne ainsi

$$
 Q\le 3b^8 \ \Longrightarrow\ 48Q\le k^6b^8
 \ \Longrightarrow\ 24frQ\le g_{\min}.
$$

Pour l’ancien plafond $B$, la réserve vaut $Q=\max(1,T_0-\kappa+B+28\Lambda)$, avec $\kappa$ la moyenne de normalisation. Il suffit que chacun des trois termes $B-\kappa$, $T_0$ et $28\Lambda$ soit majoré par $b^8$. Le [plafond signé](H3-H9-somme-locale.md) donne une réserve au plus égale. La vérification de ces bornes sur la famille à construire reste nécessaire si on emprunte ce chemin.

Le [raccord aux coordonnées](CyrilumiRaccordClasses.lean) emploie la réserve choisie $1\le q\le 3b^8$. Il demande les étiquettes admissibles, la factorisation locale des multiplicités, les identifications de réseaux et de métriques, et les hypothèses de représentation de son énoncé. Pour l’intégralité, il suffit de vérifier l’inclusion pour tous les $g$ et tous les vecteurs du réseau source de chacune des [paires de types locaux](H9-types-locaux.md). À $g$ fixé, le multiplicateur $a_g$ est le même à toutes les places. L’injectivité à l’arrivée permet alors de recoller les témoins locaux.

Les relèvements de la section 2 peuvent être choisis séparément pour chaque paire, avec les mêmes $\rho,J,I$ dans les coordonnées communes. L’ancien test sur générateurs à multiplicateur constant ne s’applique pas directement aux $a_g$ variables.

## 6. Portée

La [réduction conditionnelle](CONTROLE-CLASSES.md) reçoit les applications de transfert et les bornes en chaque point. Elle exige en même temps les données de [H4](H4-signature-definie.md) et les autres conditions arithmétiques sur **une même famille** pour chaque petit paramètre. L’existence de ces familles, la réalisation des inclusions intégrales, les bornes d’excès et les inégalités pour tous les mots restent à établir ensemble. Le calcul ne démontre ni l’optimalité de la constante 27 ni l’hypothèse de Riemann.
