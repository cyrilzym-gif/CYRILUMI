# Deux matrices entières et un entier minimal par colonne

Cyril Szymanski, avec ChatGPT et Codex · CYRILUMI · 26 décembre 2026 · [Concordance des périodes](Concordance-des-periodes-26-decembre.md)

## Construire les coefficients entiers

Sur un corps de nombres $K$ d’anneau d’entiers $\mathcal O$, écrivons $F(c)=\sum_i c_i v_i$ pour une famille finie de générateurs. Pour représenter $y$, on vérifie d’abord qu’il appartient à leur espace sur $K$. En chassant les dénominateurs, on obtient $F(c)=dy$ avec $c$ entier et $d\in\mathcal O$ non nul. Soit $G$ une matrice dont les colonnes engendrent le noyau entier de $F$.

**Int31.Fraction.soluble_iff** donne un critère nécessaire et suffisant. Il faut résoudre $Gu\equiv c\pmod{d}$ dans l’anneau fini $\mathcal O/(d)$. Pour tout relèvement $\tilde u$ d’une solution, la formule

$$
b=(c-G\tilde u)/d
$$

donne des coefficients entiers avec $F(b)=y$, puisque $FG=0$. Réciproquement, si $F(b)=y$, le vecteur $c-db$ est une relation entière, dont les coordonnées dans un système générateur donnent une solution après réduction.

Pour le même tuple et la même identification sur le corps, on applique le calcul aux images des générateurs du premier réseau dans le second, puis aux générateurs du second dans le premier. **Int31.formules** construit les deux matrices. Elles peuvent être rectangulaires. Elles certifient les deux inclusions, même en présence de relations. Sous les hypothèses de découpe, de compatibilité des plongements et de relèvement rationnel de **Int31.par_pont**, le pont des périodes fournit la première inclusion.

## Quel entier couvre les défauts d’une colonne ?

Sur les places tordues $S$ de la ligne, notons $D_0>0$ le rang, $p_y$ le premier résiduel, $e_y=v_y(p_y)$ et $J_0$ le terme de référence. Pour chaque colonne $j$, posons

$$
x_{yj}=\frac{\mathrm{jw}_{yj}}{D_0 e_y}-J_0(\mu_y,y,j),\qquad a_{pj}=\max\big(0,\max_{y\in S,\ p_y=p} x_{yj}\big).
$$

Alors l’entier

$$
n_j=\prod_{p\in p(S)}p^{\lceil a_{pj}\rceil}
$$

vérifie le critère de contrôle de l’étape 30 et **divise tout entier positif qui le vérifie**. En effet, chaque place impose à l’exposant de son premier de couvrir son défaut. Le maximum suffit pour toutes les places au-dessus du même premier. Le produit vide vaut 1. Cette minimalité concerne le critère Div30.ControleIndice.

Pour la somme pondérée des défauts, on peut éviter l’arrondi. Le poids total des places au-dessus de $p$, avec les indices de ramification, est au plus $\log p$. On obtient

$$
\mathrm{sommeE}(j)\le\sum_{p\in p(S)}a_{pj}\log p\le\log n_j.
$$

## État de la preuve

Int31.lean et Indice31.lean ont compilé localement. Les 30 contrôles d’axiomes ne signalent que propext, Classical.choice et Quot.sound. Les formules dépendent de données exactes. Il reste à obtenir les générateurs et les congruences sur les réseaux de référence et à majorer uniformément les défauts sur la même sélection que les périodes. Aucune conclusion inconditionnelle sur H10 ou l’hypothèse de Riemann n’en découle.
