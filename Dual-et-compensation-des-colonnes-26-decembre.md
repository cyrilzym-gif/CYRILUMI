# Une borne commune pour le dual et les défauts des colonnes

Cyril Szymanski, avec ChatGPT et Codex · CYRILUMI · 26 décembre 2026 · Étape 31

Cette note prolonge le [critère de concordance](Concordance-des-periodes-26-decembre.md) et la [construction des matrices entières et des indices](Matrices-entieres-et-indices-26-decembre.md). On fixe une seule entrée $Q$ de la sélection, son groupe d’ordre $g$, son rang de départ $D_0$ et ses places tordues $S$.

## Le facteur du réseau dual

Le paramètre $s$ appartient aux données arithmétiques de la ligne. Sous Ok3 pour ce paramètre, la borne du dual est $(gs)M_t^{\#}\subseteq M_t$ pour chaque tuple $t$. En appliquant le lemme de sélection au quotient dans sa base locale, on obtient

$$
v_y(\operatorname{Gm}_{t,y})\le D_0 v_y(gs),\qquad \mathrm{sommeG}\le \log g+\log s.
$$

Gram31.de_la_face utilise le témoin de la face elle-même. La spécialisation qui supprime le coût de $s$ en prenant $s=1$ exige de justifier Ok3 à cette valeur. Les preuves du dual et de la sélection sont reprises du projet Lean d’Alpöge et Claude, révision ab0b7522. Le raccord utilise les rangs et les bases de la ligne étudiée.

## Additionner avant de prendre un maximum

Pour une place $y$ au-dessus de $p_y$ et une colonne $j$, notons $e_y=v_y(p_y)$ et

$$
x_{yj}=\frac{\mathrm{jw}_{yj}}{D_0 e_y}-J_0(\mu_y,y,j).
$$

On garde le signe des défauts en les ajoutant à place fixée. Pour chaque premier sous $S$, posons

$$
b_p=\max\left(0,\max_{y\in S,\ p_y=p}\sum_j x_{yj}\right),\qquad B=\sum_{p\in p(S)}b_p\log p.
$$

Si $a_{pj}$ désigne le maximum positif pris séparément pour la colonne $j$, les deux théorèmes **Div31.compensation** et **Div31.gain** donnent

$$
\sum_j\mathrm{sommeE}(j)\le B\le \sum_j\sum_{p\in p(S)}a_{pj}\log p.
$$

En effet, la somme des défauts en chaque place de la fibre est au plus $b_p$. La somme des poids de la fibre multipliés par les indices de ramification est au plus $\log p$. Enfin, la somme des majorants colonne par colonne est positive ou nulle et majore chaque somme locale. Elle majore donc aussi $b_p$.

À titre d’illustration, sur une fibre réduite à une place, des défauts $3$ et $-2$ donnent $b_p=1$ alors que les deux majorants séparés totalisent $3$. Cet exemple numérique illustre le calcul sans présumer des valeurs des familles de référence.

## Obligation numérique qui subsiste

La troisième somme est au plus $999/1000$ par le contrôle de l’étape 30. Le théorème **Div31.ensemble31** montre qu’il suffit, sur cette même entrée, de vérifier

$$
\log g+\log s+B+\frac{999}{1000}\le m\big(c_e U-C_p F\big),
$$

avec $U=\mathcal L(B_0+N_c)$, $F=B_0\log\log x+U$ et les paramètres $c_e,C_p$ de la ligne. Cette condition porte sur le total et laisse les colonnes se compenser.

## Vérification et limites

Gram31 et Sommes31 ont compilé localement, avec onze contrôles d’axiomes usuels. Les interfaces génériques Champs30 et Champs31 ont aussi été recompilées isolément. Le test de spécialisation aux sept champs de HypsAlt reste bloqué dès l’import de ThirdPlaceSeries.Hyps. Aucune vérification du corps de cette spécialisation n’est revendiquée.

L’inégalité finale, les solutions des congruences et les identités de périodes restent à établir uniformément dans la sélection arithmétique. H10 demeure conditionnel et ces résultats ne démontrent pas l’hypothèse de Riemann.
