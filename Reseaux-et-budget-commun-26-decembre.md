# Réseaux de rang plein et budget commun aux mots

CYRILUMI · 26 décembre 2026 · Cyril Szymanski, avec ChatGPT et Codex

**Résultat sur les réseaux.** Dans le cadre de travail local, toute famille M de type `FamP` fournit la propriété `NuFull` pour chaque abscisse $x>x_1$ et chaque indice existant à cette abscisse. Ainsi, pour chaque mot, le réseau de division est de type fini sur l’anneau des entiers et engendre son espace sur le corps. La positivité du rang reste une condition distincte, car l’espace nul satisfait aussi ces deux propriétés.

## Comment obtenir le réseau avant et après décalage

Fixons une ligne et un mot. On utilise le premier T enregistré pour ce mot.

1. **Finitude.** Hors des places de caractéristique résiduelle T, l’inclusion locale de `nuDef` contrôle l’image du module de départ par le réseau ordinaire. Au-dessus de T, la donnée `lat.atT` fournit les images complexes à prendre en compte. Il n’y a qu’un nombre fini de ces places. On additionne les modules images correspondants et l’image ordinaire. La somme est de type fini.
2. **Recollement.** L’image du module de départ est localement contenue dans cette somme à chaque place finie. Pour un vecteur donné, l’idéal des scalaires qui le font entrer dans la somme ne peut être contenu dans aucun idéal maximal. Il est donc égal à l’anneau entier. L’inclusion est globale. La noethérianité et l’injectivité de l’application donnent la finitude du module initial.
3. **Espace engendré.** Parmi les deux premiers distincts q et d des données de référence, on choisit une place au-dessus d’un premier différent de T où l’égalité locale requise est disponible. Un premier dénominateur fait entrer l’image d’un vecteur dans le réseau ordinaire. Un second, non nul à la place choisie, ramène le vecteur dans le module de départ. Sur le corps, on inverse leur produit.
4. **Décalage.** L’identité `nprimeDef` exprime le réseau de division par multiplication par un idéal fractionnaire non nul. Un dénominateur commun de cet idéal donne une injection dans le module précédent. Un élément entier non nul de l’idéal conserve l’espace engendré. On obtient `nuFull_reel`, puis `nuFullF_reel`.

## Le coût local à bases fixées

Le support minimal réunit les places tordues et les places où la valuation du déterminant de Gram au niveau principal est non nulle. Hors des places tordues, la condition H0 ramène au niveau principal. La preuve `support_min` montre que tout support admissible ayant les mêmes valuations contient cet ensemble.

On normalise les valuations de Gram par la dimension positive de la base et on retient les écarts signés exacts pour les mineurs. Le coût obtenu est

$$
B=\sum_j l_3(j)+2F+G+\sum_j\bigl(E_1(j)+E_2(j)\bigr)+E_3,
$$

où $F$ est le terme de poids, $G$ la somme de Gram normalisée, $E_2$ la somme pondérée des écarts sur les places tordues et $E_3$ la somme pondérée de $2/\ell_y^2$ sur le support minimal. Le paramètre de petitesse peut être pris égal à $Q=\max(1,B+h+28\lambda)$.

Sous les conditions de chaîne, de réseau, de support du décalage, de dimension et de bonne formation, `exact_budget` caractérise l’existence des entrées locales pour les bases retenues. Il faut et il suffit de vérifier les inégalités suivantes, avec $A_R=\sum_{j,\rho}p_q(j)w(j,\rho)\log\Omega$.

- $\sum_j h_X(j)\leq\sum_j l_6(j)$ et $0\leq 3\delta\leq 1$.
- $B\leq R.\mathrm{errB}+2F+A_R$.
- Pour $\delta>0$, $B\leq 1/(3\delta)-h-28\lambda$. Pour $\delta=0$, cette contrainte disparaît.
- $\lambda\leq R.\mathrm{lam0}$ et $28\leq R.C_0$.

La nécessité utilise la positivité des poids et la minimalité du support. Pour la suffisance, les résidus exacts et le choix de Q donnent les valeurs intermédiaires. Le théorème `un_seul_budget` montre que, pour le calibrage construit sur une ligne fixée, le contrôle du mot distingué suffit pour tous les mots. Les chaînes d’opérateurs restent propres à chacun d’eux.

## Une même sélection

Le théorème `au_meme_seuil` donne sous l’hypothèse explicite `Famille28` le paquet de division, le passage complexe et les identités de Gram au même seuil. Les équivalences déjà données sur la face sont retrouvées exactement par leurs colonnes. Le recollement du réseau de sortie RR utilise les tests locaux d’inclusion et de relèvement. Le [calibrage uniforme](Calibrage-uniforme-26-decembre.md) et les [identifications intégrales](Colonnes-et-identifications-26-decembre.md) concernent la même entrée.

**Limites.** Il reste à réaliser sur les familles arithmétiques les données géométriques, les identifications de la face et leurs tests, la positivité des rangs, les chaînes et leurs bornes, les conditions numériques et le passage complexe. La réalisation simultanée de H3, H4 et H9 reste ouverte.

Le contrôle local sous Lean 4.33.1 porte sur 17 modules. Les 76 rapports d’axiomes ne mentionnent que `propext`, `Classical.choice` et `Quot.sound`. La chaîne emploie des extraits de la formalisation d’Alpöge et Claude, révision `ab0b7522`. Les deux tentatives natives s’arrêtent avant l’examen des preuves, sur les imports de `RecBridge` et de `ThirdPlaceSeries.Hyps`. Ce dépôt présente ici une note de recherche sur ces vérifications locales.
