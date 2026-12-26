# Le budget du transfert donne aussi le rapport des niveaux

**CYRILUMI · 26 décembre 2026 · Complément à la [sélection commune](H3-H9-paquet-numerique.md)**

Cyril Szymanski avec ChatGPT et Codex. [Preuve Lean](CyrilumiNiveauxDuPaquet.lean) et [journal de contrôle](CONTROLE-NIVEAUX-DU-PAQUET.md). Les définitions arithmétiques de référence sont celles de [PrimeDegreeVariant, révision ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522), lignes 1055–1078 et 1154 et suivantes, dans la formalisation d’Alpöge et Claude.

## 1. Un test numérique exact

Fixons un point $D$ et une source $S$. Posons $g=\min(g_0,g_1)$ et notons $f,r$ les paramètres entiers de $D.R$. Les deux niveaux sont premiers, donc $g>0$. Avec la normalisation $\delta=8fr/g$, le théorème **prime_iff** donne, pour tout réel $q$,

$$
3\delta q\leq 1\quad\Longleftrightarrow\quad 24frq\leq g .
$$

Le calcul est une multiplication par $g$, strictement positif. Il ne demande aucune division par $fr$. Soit $B$ une réserve réelle. La quantité $24fr$ est positive ou nulle. Le lemme **room_iff** donne donc

$$
\bigl(\exists q\geq1,\quad B\leq q,\quad 3\delta q\leq1\bigr)
\quad\Longleftrightarrow\quad
24fr\max(1,B)\leq g .
$$

Dans le sens direct, $\max(1,B)\leq q$ suffit. Dans le sens réciproque, prendre $q=\max(1,B)$. L’équivalence vaut aussi quand $B<1$.

## 2. Une capacité calculée sur le réseau choisi

Dans la notation de la [preuve numérique](H3-H9-paquet-numerique.md), retenir le mot distingué $u_0$ et poser

$$
B=D_{u_0}+N.\mathrm{hh}+28N.\mathrm{la},\qquad Q_{\min}=\max(1,B).
$$

Ici $D_{u_0}$ est la somme majorante issue des places de la base $S$. Dès que $24frQ_{\min}\leq g$, **packetAtFloor** construit les champs de capacité du paquet avec $Q=Q_{\min}$. Les données de régularité, de pente, de normalisation et des lignes de chaque mot restent requises. En sens inverse, **Packet.floor_test** déduit ce test de tout paquet avec la même formule de dispersion. Cette capacité est minimale pour la réserve choisie. La somme majorante peut dépasser le coût effectif.

Le test porte sur un seul mot pour la capacité. Les plafonds de division restent à vérifier pour chaque mot. Il n’y a pas de maximum sur les mots ni de changement de réseau.

## 3. Des facteurs locaux à la présentation du transfert

Puisque $Q\geq1$, on obtient $4fr\leq24frQ\leq g$. C’est la condition **LevelRatioBound**, sous la forme entière employée dans **Packet.levels**. Cette étape utilise le budget du point. La condition **SizeG** reste utile pour le second choix de capacité $3b^8$.

Sur la donnée de niveaux **Prov**, les hypothèses **adm3_alt** et **LocalMultiplicityFactor** apportent un étiquetage admissible ainsi que des factorisations et des inégalités locales. Avec le rapport ci-dessus, le lemme de référence **latticeChain_succ_of_partial** à constante $8$ donne les multiplicités globales. Au niveau de départ la multiplicité est $1$. Au niveau d’arrivée, avec $\bar n=\mathrm{nbar}(D)$, elle vérifie

$$
(1-\delta)\bar n\leq n_s\leq(1+\delta)\bar n.
$$

Le lemme **ArithmeticRows.presentation** transporte ces estimations aux caractères employés par les projecteurs. Les données de **Prov** donnent aussi la famille de représentations retenue et l’identité des ordres de groupe. Les réseaux locaux, les deux plongements, les métriques et les équations des lignes de **Linked** restent ceux de la réalisation. On obtient **Presentation S** pour la même source qui porte les inégalités numériques.

## 4. Portée pour la sélection

**RowsOn.constructed** passe de **RowsOn** à **ConstructedOn** avec les mêmes témoins de constante, de seuil et de réseau. **stable_rows** effectue ce remplacement dans la quatrième prémisse de [select_packet](CyrilumiPaquetCommun.lean), sans modifier les conditions de masse, de comptage ou de division.

Ce calcul dispense de fournir séparément la capacité, le rapport des niveaux et les estimations de multiplicité globale dès que les entrées locales et le test sont établis. Il reste à réaliser toutes ces entrées dans la famille de référence et à vérifier le raccord complet en Lean. Le test numérique explicite ne constitue pas un calcul sur une famille instanciée.
