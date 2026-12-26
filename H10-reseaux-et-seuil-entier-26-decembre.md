# Deux réseaux de type fini et un test exact pour la neuvième condition de H10

Cyril Szymanski, avec ChatGPT et Codex · CYRILUMI · 26 décembre 2026

[Bornes locales sur une même entrée](Trois-sommes-locales-26-decembre.md)

## Le réseau arithmétique des lignes

Sur chaque membre $D=M.D(x,i)$ d’une famille FamP, pour $x>M.x_1$, le réseau des lignes RR est de type fini sur l’anneau des entiers du corps de coefficients. Le théorème Int30.fini_famille utilise la présentation entière des lignes et la finitude des niveaux actifs. La plénitude exige en outre que les lignes rationnelles de chaque tuple utilisé engendrent tout l’espace sur le corps. Int30.plein_famille établit cette équivalence.

Pour identifier les réseaux sur un tuple utilisé, prenons des générateurs $s_i$ au départ et $b_j$ à l’arrivée. Pour le transfert $f$ fixé, il suffit de trouver deux matrices à coefficients entiers au sens de cet anneau telles que

$$
f(s_i)=\sum_j A_{ij}b_j,\qquad b_j=\sum_i B_{ji}f(s_i).
$$

Chaque égalité donne une inclusion. Les générateurs pouvant être redondants, les matrices peuvent être rectangulaires. Int30.equivalence vérifie ce critère dans les deux sens sous les conditions de formation et d’identification des tuples. L’accord métrique utilise aussi les matrices de Gram. Les coefficients effectifs restent à déterminer sur les mêmes lignes.

## La finitude de Nlam

Fixons $D$, un mot $u$ et une place $w$. Écrivons $O_w$ pour l’anneau de valuation, $j$ pour le plongement initial et $F$ pour l’opérateur complexe intervenant dans Nlam. Le réseau de départ $L$ est contenu dans le réseau initial de type fini. Considérons

$$
B=\{x\in L\mid \exists y,\ j(y)=F(j(x))\}.
$$

C’est un sous-module du réseau initial sur l’anneau noethérien $O_w$. Il est donc de type fini. L’injectivité de $j$ rend le représentant $y$ unique et la compatibilité des scalaires rend l’application $x\mapsto y$ linéaire sur $O_w$. Son image est exactement Nlam. Ce raisonnement évite de supposer la rationalité de $F$ sur tout l’espace. Il ne fait intervenir aucune des neuf conclusions de H10.

## Un seul scalaire par place

Posons $q_w=\lceil e_w m E_T(w)\rceil$, où $e_w$ est l’indice de ramification. Par surjectivité de la valuation, choisissons $a_w$ de valuation $q_w$. La condition Conclusion5Sharp équivaut à la vérification suivante pour chaque place au-dessus de $T$.

Sur un système fini de générateurs de Nlam, les images de la colonne composée, multipliées par $a_w$ via le plongement complexe, doivent appartenir à l’image du réseau final.

En effet, si $v_w(c)\geq e_w m E_T(w)$ est entier, alors $v_w(c)\geq q_w$ et $c/a_w$ appartient à $O_w$. On multiplie chaque représentant final par ce quotient puis on étend par linéarité. Réciproquement, la condition universelle s’applique à $a_w$ et aux générateurs. On peut même employer sur chaque générateur un coefficient différent, de valuation finie au plus $q_w$, si son image est entière.

Les modules locaux Int30, Seuil30 et Fini30 ont compilé. Les théorèmes H10.fini, H10.tests_iff et H10.au_seuil précisent la portée du résultat. La finitude est existentielle. L’intégralité au seuil et la réalisation simultanée des hypothèses sur les familles de référence restent à établir.
