# H9 — Intégralité de la moyenne réduite sur un bloc de formes

**CYRILUMI · 25 décembre 2026 · Résultat local**

Cyril Szymanski avec ChatGPT et Codex. Cette note s’appuie sur la [formalisation d’Alpöge et Claude, révision ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Les objets de départ sont ceux de [RowLat](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/RowLat.lean#L44-L200). Les résultats de projection et de stabilité employés proviennent en particulier de [CxPassSand](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/CxPassSand.lean#L84-L364).

## 1. Le résultat et ses hypothèses

Dans le [critère des doubles classes](H3-H9-classes.md), il fallait justifier une inclusion de réseaux avec un multiplicateur plus petit que l’ordre du sous-groupe d’arrivée. Nous établissons cette inclusion pour deux niveaux d’un **même bloc de formes**.

Fixons un corps de nombres $K$ à involution, une place infinie compatible avec la conjugaison, un groupe fini $G$ et un bloc $B$ satisfaisant la condition de validité $B.\mathrm{Ok}(s)$. Fixons un ensemble fini $X$ de caractères absolument irréductibles et un sous-espace $Z$ de formes stable sous la représentation $r$ de ce bloc. Les niveaux $\ell_0=(X,P_0,\psi_0)$ et $\ell=(X,P,\psi)$ peuvent avoir des sous-groupes et des caractères de niveau différents.

Notons $A_\ell$ le réseau projeté du bloc, appelé **abelian₂** dans la formalisation. Par définition, il est l’image par la matrice $Pq_\ell$ du réseau $Mt_\ell$. Notons $F_\ell$ sa réalisation dans les formes par **toF** et $e_\ell$ le projecteur de caractère au niveau d’arrivée. Le théorème [block_transport](CyrilumiBlocsLocaux.lean) donne, pour tout $g\in G$,

$$
 a_g e_\ell r(g) F_{\ell_0}(A_{\ell_0})\ \subseteq\ F_\ell(A_\ell),
 \qquad a_g=[P:P\cap g P_0 g^{-1}].
$$

Il ne demande aucune divisibilité supplémentaire sur le réseau projeté. Le résultat vaut aussi lorsque les caractères sont incompatibles, car la projection concernée s’annule.

## 2. Pourquoi l’intégralité survit à la projection

**Avant projection.** Pour $x=Pq_{\ell_0} f$ avec $f\in Mt_{\ell_0}$, le vecteur $u=vE_{\ell_0}f$ appartient au réseau entier du bloc. Il vérifie l’équation propre de $P_0$. Le [calcul matriciel](CyrilumiMatrices.lean) identifie la matrice de l’idempotent de niveau et le projecteur de caractère. Le regroupement de la somme par classes s’applique donc à $u$. Le vecteur

$$
 w=a_g e_\ell r(g)u
$$

est entier dans les coordonnées du bloc. La stabilité du sous-espace associé à $X$ et l’appartenance au niveau d’arrivée permettent de l’écrire $w=vE_\ell f'$ avec $f'\in Mt_\ell$.

**Après projection.** Le point délicat est de montrer que $Pq_\ell f'$ convient. On compare les projections orthogonales dans le niveau plein, de sous-groupe trivial. Le lemme **within_full** y identifie la projection du vecteur de départ avec celle calculée à son niveau. L’action de $g$, le projecteur d’arrivée et le scalaire $a_g$ transportent la relation d’orthogonalité. Le lemme **projected_scaled** redescend au niveau d’arrivée et applique l’unicité de la projection. Le témoin voulu est donc $y=Pq_\ell f'$.

Cette preuve utilise l’intégralité de $w$ avant projection. Elle n’exige pas que le projecteur orthogonal conserve tout le réseau entier.

## 3. Application aux coordonnées locales

Le [critère de bloc commun](CyrilumiBlocCommun.lean) sépare les identifications restant à prouver de l’inclusion qui vient d’être obtenue. Soient $L_0,L$ les réseaux locaux en coordonnées, $J,I$ leurs applications vers un espace portant la représentation $\rho$. On demande deux matrices de coordonnées $R_0,R$ telles que

$$
 L_0\subseteq R_0 A_{\ell_0},\qquad R A_\ell\subseteq L.
$$

On demande aussi deux applications linéaires $u,j$ à valeurs dans un espace commun, $u$ injective, vérifiant

$$
 u\rho(g)J R_0 x=j r(g)F_{\ell_0}x,\qquad
 u I R y=j F_\ell y
$$

pour tous les vecteurs et tout $g$. En sommant la première égalité sur le sous-groupe d’arrivée avec les coefficients du projecteur, puis en appliquant la seconde et l’injectivité, on obtient

$$
 a_g e_\ell^\rho \rho(g)J(L_0)\ \subseteq\ I(L).
$$

Le bloc, les matrices et les applications de comparaison peuvent dépendre de la paire de types locaux. Si les types coïncident à chaque place, le lemme **shared_diagonal** ramène le test aux paires diagonales du [petit ensemble déjà déterminé](H9-types-locaux.md). Le lemme **shared_pairs** fournit précisément la condition locale requise par [class_maps_of_types](CyrilumiRaccordClasses.lean).

## 4. Ce qui reste ouvert dans la voie CYRILUMI

Au sein du bloc commun, le facteur $a_g$ est justifié à partir des définitions des réseaux. Il reste à construire les données de comparaison pour les points de la famille et à vérifier la coïncidence des types si on utilise la réduction diagonale. Le choix du même $X$ et du même $Z$ aux deux niveaux est essentiel à l’argument donné.

Les hypothèses métriques et de multiplicité, les majorations d’excès et de prix pour H3 et H9, ainsi que les conditions de volume H4, restent à établir simultanément. La [marge de 27 fois le logarithme du cardinal du groupe](H3-H9-classes.md) demeure conditionnelle. Aucune conclusion inconditionnelle sur les zéros de la fonction zêta n’en découle ici.

## 5. Reproduction et contrôle

Installer les dépendances des [sept modules de l’étape précédente](CONTROLE-CLASSES.md) avec Lean 4.33.1. Le [script d’extraction](extraire_blocs.py) lit dix modules déjà présents dans les sources de la révision indiquée. Il contrôle leurs empreintes, assemble les extraits nécessaires et vérifie l’empreinte du résultat après normalisation des fins de ligne. Il refuse de remplacer un fichier différent. L’extraction et le contrôle ont été essayés dans un répertoire temporaire avec une copie des dix sources de référence.

```text
python -B extraire_blocs.py chemin/vers/riemann-hypothesis/src
python -B extraire_blocs.py chemin/vers/riemann-hypothesis/src --check
BlocsLocaux.lean bc358fd6d7c888bc559bfb92433e2fae52151833e73a6691879735b2f5337407
```

Après mise en place de LEAN_PATH, compiler dans l’ordre suivant. La [relecture](RelecturePortee.lean) soumet au noyau les déclarations du module d’extraits et des trois modules CYRILUMI. Elle laisse les imports extérieurs précompilés. Les neuf théorèmes des trois fichiers CYRILUMI font aussi l’objet d’un relevé des axiomes. Les avertissements de style, de variables et de tactiques inutilisées sont omis.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o BlocsLocaux.olean BlocsLocaux.lean
Exit = 0 | 89.5 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiMatrices.olean CyrilumiMatrices.lean
'Cyrilumi.BlocsEntiers.ep_matrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BlocsEntiers.ep_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BlocsEntiers.raw_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 58.1 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiBlocsLocaux.olean CyrilumiBlocsLocaux.lean
'Cyrilumi.BlocsEntiers.within_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BlocsEntiers.projected_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BlocsEntiers.block_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 54.3 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiBlocCommun.olean CyrilumiBlocCommun.lean
'Cyrilumi.BlocsEntiers.Shared.test' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BlocsEntiers.shared_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BlocsEntiers.shared_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 51.7 s

lean --tstack=131072 -j 2 --run RelecturePortee.lean BlocsLocaux CyrilumiMatrices CyrilumiBlocsLocaux CyrilumiBlocCommun
Lecture de BlocsLocaux
Lecture de CyrilumiMatrices
Lecture de CyrilumiBlocsLocaux
Lecture de CyrilumiBlocCommun
Socle extérieur, 11288 modules. Aucun module cible déjà chargé.
OK BlocsLocaux | déclarations soumises 412 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiMatrices | déclarations soumises 6 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiBlocsLocaux | déclarations soumises 6 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiBlocCommun | déclarations soumises 9 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 4 modules.

Exit = 0 | 30.3 s
```
