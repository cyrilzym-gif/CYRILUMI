# Une base commune pour les matrices de périodes

Cyril Szymanski, avec ChatGPT et Codex · CYRILUMI · 26 décembre 2026

[Étape précédente](Selection-rangs-et-bornes-26-decembre.md)

## Construire le transfert de droite

Fixons une entrée arithmétique $Q$. On note $Y$ le repère complexe de droite, $Z_u$ celui de gauche pour le mot $u$, et $W$ le sous-espace cible de droite. Pour un repère inversible $X$, posons $G(X)=(X^{-1})^*X^{-1}$. Le carré de la norme dans ce repère est $x^*G(X)x$.

Choisissons une seule base orthonormée $(b_k)$ de $W$ de la dimension requise. Elle servira pour tous les mots. Posons

$$
w_j=\sum_k \overline{(Y^{-1})_{kj}}\,b_k,\qquad S(y)=\sum_j \overline{y_j}\,w_j.
$$

Avec le produit hermitien antilinéaire en première variable, l’orthonormalité donne $\langle w_i,w_j\rangle=G(Y)_{ji}$. L’inversion des deux indices est essentielle. Par développement de la norme, on obtient $\|S(y)\|^2=y^*G(Y)y$. Le transfert antilinéaire de droite est ainsi explicite.

## Ce qui reste à vérifier par mot

Soient $A_u$ la matrice des périodes arithmétiques et $R_u$ la matrice des périodes analytiques de coefficients $\langle b_k,P_u e_i\rangle$ en ligne $i$ et colonne $k$. Un critère suffisant consiste à trouver, pour chaque $u$, un scalaire non nul $a_u$ et une matrice $U_u$ tels que

$$
U_u^*G(Z_u)U_u=G(Z_u),\qquad A_u=a_u\,U_u^{\mathsf T}R_uY^{-1}.
$$

La première identité préserve la norme de gauche. La seconde compare les périodes sur les vecteurs de base. La bilinéarité étend cette comparaison à tous les vecteurs. La transposée ordinaire intervient ici, alors que la première égalité fait intervenir l’adjoint.

## Portée de la vérification

Le module local Geo30 a compilé dans l’environnement de travail. Les dix contrôles d’axiomes ne signalent que les axiomes usuels de Lean. Geo30.matrices construit les données matricielles à partir de cette concordance. Geo30.iso donne L1e avec la compatibilité complexe requise. Geo30.donnees raccorde ce résultat à l’étape précédente.

L’existence d’une base qui réalise simultanément ces égalités sur les familles arithmétiques de référence reste ouverte. La compilation locale de ce critère ne démontre ni H10 ni l’hypothèse de Riemann.
