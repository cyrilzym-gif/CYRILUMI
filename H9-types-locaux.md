# H9 — Combien de types locaux faut-il contrôler ?

**CYRILUMI · 25 décembre 2026 · Condition suffisante pour l’intégralité**

Cyril Szymanski avec ChatGPT et Codex. Nous utilisons les données [IndefData, RR et H0](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/IndefSide.lean#L241-L295) de la formalisation d’Alpöge et Claude, révision ab0b7522. Le but est de vérifier l’hypothèse entière du [passage par les orbites](H3-H4-H9-orbites.md) à partir des réseaux locaux.

## 1. Un type ordinaire et les exceptions

Fixons un point. Appelons $A$ et $B$ les deux données en coordonnées. Le type local de $A$ en une place finie $w$ est $\mu_A(w)$ et son ensemble fini de places tordues est $T_A$. Les notations sont analogues pour $B$. Les deux données partagent le même type de base $t_0$. Supposons les clauses `H0` des deux côtés. On considère

$$
 \mathcal P=\{(t_0,t_0)\}\cup
 \{(\mu_A(w),\mu_B(w)):w\in T_A\cup T_B\}.
$$

Pour toute place hors de $T_A\cup T_B$, la paire des types est $(t_0,t_0)$. Toutes les places sont donc couvertes et

$$
 \boxed{\quad \#\mathcal P\le 1+\#(T_A\cup T_B).\quad}
$$

Des places distinctes peuvent donner la même paire. Cette borne ne suppose pas que l’ensemble abstrait de tous les types possibles soit fini. Elle ne demande pas que les deux ensembles de places coïncident.

## 2. Un test en coordonnées

Écrivons $A_t$ pour l’image du réseau local de type $t$ par sa matrice de coordonnées, et $B_u$ pour l’image d’arrivée. La condition de régularité du côté de départ fournit des générateurs finis $F_t$ de $A_t$. Leur existence dans Lean ne les énumère pas. Soit $S$ un ensemble fini rencontrant chaque double classe $HdH_0$. On conserve les seuls représentants $d$ pour lesquels les deux caractères coïncident sur les éléments reliés par $hd=dk$, comme dans la [preuve sur les générateurs](CyrilumiDoubles.lean). Appelons $S'$ cette sélection.

Pour chaque $(t,u)\in\mathcal P$, chaque $d\in S'$ et chaque $x\in F_t$, il suffit de trouver $y\in B_u$ tel que

$$
 I y= a P \rho(d)Jx .
$$

Le scalaire $a$ est fixé, avec $a=|H|$ dans l’application. Les applications $J$ et $I$ vont dans le même espace de représentation et $P$ est le projecteur d’arrivée. On suppose que l’image de $J$ est contenue dans celle du projecteur de départ, que $I$ est injective et que son image contient celle de $P$.

**Le nombre de tests d’appartenance** pour des générateurs et des représentants donnés est $\#S'\sum_{(t,u)\in\mathcal P}\#F_t$. La borne sur le nombre de paires est formalisée. Ce décompte par multiplication ne chiffre ni le temps de calcul ni les dimensions des réseaux. Il ne couvre pas les vérifications préalables des caractères, des applications et des générateurs.

## 3. Pourquoi cela suffit après recollement

Le [module sur les types locaux](CyrilumiTypesLocaux.lean) applique d’abord le critère des doubles classes à chaque paire. On peut alors utiliser tout $g\in G$ et tout vecteur de $A_t$.

Soit $x$ dans le réseau global de départ. Choisissons $u_*$ tel que $Iu_*=P\rho(g)Jx$. Pour chaque place $w$, il existe un dénominateur $c_w$ admis en $w$ tel que $c_w x\in A_{\mu_A(w)}$. Le test étendu donne $y_w\in B_{\mu_B(w)}$ avec

$$
 I y_w=aP\rho(g)J(c_w x)=I(c_w a u_*).
$$

Par injectivité, $y_w=c_w a u_*$. Ces relations, avec des dénominateurs qui peuvent varier d’une place à l’autre, prouvent que $a u_*$ appartient au réseau global d’arrivée. Son image est bien $aP\rho(g)Jx$.

Les tests par types portent sur des images de réseaux avant localisation. Ils sont **suffisants**. Nous n’affirmons pas que ces tests plus forts soient nécessaires pour une inclusion entre les réseaux recollés.

## 4. Construction du sous-module stable

Soit $B_{\rm gl}$ le réseau global d’arrivée en coordonnées. Considérons

$$
 M=\bigcap_{g\in G}(aP\rho(g))^{-1}\bigl(I(B_{\rm gl})\bigr).
$$

Chaque terme de l’intersection est un sous-module sur l’anneau des entiers. Le changement d’indice $g\mapsto gh$ donne la stabilité de $M$. Le test sur les orbites donne $J(A_{\rm gl})\subseteq M$. Le cas $g=1$ donne $aP(M)\subseteq I(B_{\rm gl})$. Réciproquement, l’existence d’un sous-module stable avec ces deux inclusions implique le test sur les orbites. Ainsi le sous-module peut être construit sans l’imposer comme une donnée indépendante. La preuve ne demande pas qu’il soit de type fini ou de rang maximal.

Le [raccord au modèle](CyrilumiTestsLocaux.lean) applique ce résultat à la représentation de niveau avec $a=|H|$. Les caractères sont relevés dans les unités entières. Le critère de compatibilité se lit directement sur leurs valeurs initiales. Le raccord conserve les hypothèses sur les premiers, les multiplicités, les métriques et le réseau d’arrivée. Il permet d’obtenir `OrbitMaps` à partir des tests et de ces données.

## 5. Limite de la réduction

La preuve donne un ensemble fini de vérifications **pour chaque point fixé**. Il manque encore une construction et des preuves uniformes pour les familles visées, y compris les conditions de volume de [H4](H4-signature-definie.md), les bornes d’excès et les inégalités de prix par mot. Le cas abstrait où une inclusion échoue dans la [note sur les orbites](H3-H4-H9-orbites.md) montre l’importance d’une vérification effective. L’implication finale concernant les zéros reste conditionnelle.

## 6. Reproduction et contrôle

Préparer les dépendances indiquées dans le [journal des orbites](CONTROLE-ORBITES.md), dont le fichier des multiplicités reconstitué par le script et le module sur les doubles classes. Compiler les deux fichiers ci-dessous dans l’ordre indiqué avec Lean 4.33.1. Le [script de relecture](RelecturePortee.lean) vérifie les déclarations des deux modules en gardant les imports extérieurs précompilés. Les contrôles d’axiomes portent sur les preuves sous hypothèses. Les avertissements de style et de variables de section inutilisées sont omis.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiTypesLocaux.olean CyrilumiTypesLocaux.lean
'Cyrilumi.TypesLocaux.stable_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.TypesLocaux.pairs_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.TypesLocaux.mem_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.TypesLocaux.finite_generators' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.TypesLocaux.glued_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 58.6 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiTestsLocaux.olean CyrilumiTestsLocaux.lean
'Cyrilumi.Cotes.Representations.orbit_maps_of_types' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 60.7 s

lean --tstack=131072 -j 2 --run RelecturePortee.lean CyrilumiTypesLocaux CyrilumiTestsLocaux
Lecture de CyrilumiTypesLocaux
Lecture de CyrilumiTestsLocaux
Socle extérieur, 11279 modules. Aucun module cible déjà chargé.
OK CyrilumiTypesLocaux | déclarations soumises 7 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiTestsLocaux | déclarations soumises 6 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 2 modules.

Exit = 0 | 31.6 s
```
