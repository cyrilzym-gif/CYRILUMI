# Concordance des périodes dans une base commune

Cyril Szymanski, avec ChatGPT et Codex · CYRILUMI · 26 décembre 2026 · [Étape 30](H10-selection-commune-26-decembre.md)

## Quel calcul suffit sur une ligne ?

Fixons une entrée arithmétique et une base orthonormée $e$ de l’espace des périodes de droite, commune à tous les mots $u$. Notons $A_u$ la matrice arithmétique, $R_u$ celle des périodes analytiques dans cette base, et $Z_u,Y$ les matrices de normalisation de Geo30. Posons

$$
C_u=Z_u^{\mathsf T}A_u,\qquad H_u=Z_u^{\mathsf T}(R_uY^{-1}),\qquad N_u=C_u^*C_u,\quad M_u=H_u^*H_u.
$$

Sous les hypothèses de chaînes de la ligne, **Geo31.equivalence** et **Geo31.rapport_iff** réduisent la concordance de Geo30 à un test exact. Pour chaque mot, calculer

$$
r_u=\begin{cases}1 & H_u=0,\\ \operatorname{Re}\big(\operatorname{tr}N_u/\operatorname{tr}M_u\big)& H_u\ne0.\end{cases}
$$

Il faut et il suffit de vérifier $r_u>0$ et **toutes les entrées** de $N_u=r_uM_u$. La trace fixe le seul facteur possible lorsque $H_u\ne0$. Si $H_u=0$, le test impose aussi $C_u=0$.

## Construction du changement de coordonnées

Écrivons $a=\sqrt{r_u}$. L’égalité des matrices de Gram donne une isométrie $aH_ux\mapsto C_ux$ entre les images. Les noyaux coïncident, ce qui rend cette application bien définie même en rang incomplet. En dimension finie, elle se prolonge en une matrice unitaire $J$. Les chaînes donnent l’inversibilité de $Z_u$. En posant $U_u=Z_uJ^{\mathsf T}Z_u^{-1}$ et $G(Z)=(Z^{-1})^*Z^{-1}$, on obtient

$$
U_u^*G(Z_u)U_u=G(Z_u),\qquad A_u=a\,U_u^{\mathsf T}R_uY^{-1}.
$$

Réciproquement, la concordance avec un facteur complexe non nul donne la proportion avec le carré de son module. Le calcul conserve le facteur $Y^{-1}$ des deux côtés de l’équivalence sans simplifier par $Y$.

## Portée de la vérification

Geo31.lean a compilé localement. Les neuf déclarations contrôlées par Lean ne dépendent que de propext, Classical.choice et Quot.sound. Le prolongement utilise le choix classique.

La base commune, les chaînes et les égalités sur les familles arithmétiques de référence restent à établir ensemble. Cette réduction ne démontre ni H10 sans hypothèses ni l’hypothèse de Riemann.
