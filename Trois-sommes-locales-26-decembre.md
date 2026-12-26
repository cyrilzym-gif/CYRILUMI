# Trois sommes locales sur une même entrée arithmétique

Cyril Szymanski, avec ChatGPT et Codex · CYRILUMI · 26 décembre 2026

[Construction des matrices de périodes](Matrice-commune-des-periodes-26-decembre.md)

## Une majoration sans condition sur la taille du support

Pour une place finie $y$ de $K$, notons $p_y$ sa caractéristique résiduelle, $e_y$ son indice de ramification, $\ell_y=p_y/\sqrt{e_y}$ et $\lambda_y=\log N(y)/[K:\mathbb Q]$. Si $n$ est un entier strictement positif, la factorisation de l’idéal $(n)$ donne, pour tout ensemble fini $S$ de places,

$$
\sum_{y\in S}\lambda_y v_y(n)\leq \log n.
$$

Dans chaque fibre de $y\mapsto p_y$, on applique cette inégalité à $n=p_y$. Comme $v_y(p_y)=e_y$, la somme corrective vérifie

$$
\sum_{y\in S}\lambda_y\frac{2}{\ell_y^2}
\leq 2\sum_{p\in p(S)}\frac{\log p}{p^2}
\leq 2\frac{4995}{10000}=\frac{999}{1000}.
$$

Le calcul utilise la borne intermédiaire sur les nombres premiers du module PlaceSumSquares du projet de référence, révision ab0b7522. Le théorème local Div30.troisieme en déduit la majoration de la troisième somme pour chaque paquet considéré.

## Les deux autres vérifications

Fixons une entrée $Q$ et sa dimension $D_0$. Pour Gram, posons $a=\#Q.G$. Si chaque matrice locale $X_y$ du support admet un témoin $Y_y$ avec $X_yY_y=aI$ et $v_y(\det Y_y)\geq 0$, alors $v_y(\det X_y)\leq D_0v_y(a)$. La première inégalité de cette note donne donc une borne de $\log a$ après normalisation.

Pour chaque colonne $j$, il suffit de trouver un entier $n_j>0$ tel que $\log n_j\leq wU$ et, aux places tordues, des diviseurs positifs $d_{yj}$ de $n_j$ vérifiant l’inégalité d’indice

$$
\mathrm{jw}_{yj}\leq D_0\left(e_y J_0(\mu_y,y,j)+v_y(d_{yj})\right).
$$

On majore $v_y(d_{yj})$ par $v_y(n_j)$ avant de sommer. La deuxième somme est ainsi au plus $wU$. Ici $U$ désigne l’unité de coût de l’étape précédente.

## Portée

Les deux contrôles portent sur les données initiales de la même entrée $Q$. Sous les hypothèses de taille et de cardinalité du projet, le budget local se ferme si $C_p\geq 0$ et $2C_p+w+1/4\leq S$. Le module Borne30Primes a compilé localement avec neuf contrôles d’axiomes usuels. Les témoins de Gram et les indices restent à établir sur les familles de référence. Ces résultats ne suffisent pas à démontrer H10.
