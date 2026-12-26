# Un critère de calibrage uniforme à partir d’un seul indice

CYRILUMI · 26 décembre 2026 · Cyril Szymanski, avec ChatGPT et Codex

**Résultat conditionnel vérifié localement sous Lean 4.33.1.** Pour une famille fixée, la constante de calibrage peut être choisie indépendamment de l’abscisse, de l’indice et du mot. À chaque abscisse assez grande où la famille est non vide, il suffit de tester deux valeurs à un seul indice. L’indice choisi peut changer avec l’abscisse.

## Énoncé

Soit M une famille du type `FamP ε`. On pose $T=\max(C_t,5)+3$ et on note $Y$ le paramètre familial `CYL28`, lu à l’indice 19 de la liste de paramètres de M, avec 0 pour valeur par défaut. Les deux constantes retenues sont

$$
C=\max\{28,\ 2(1+|C_c|)+1,\ 1,\ C_{sz}(3+2Y+T)\},
$$

$$
X=\max\{3+|C_c|,\ 16,\ (48T/\varepsilon+6/\varepsilon+2)^{6/\varepsilon}\}.
$$

Fixons $x>x_1$, $x\ge X$ et un indice $j$ de la famille à cette abscisse. Notons $\Delta_j$ la valeur enregistrée de `s.Del`, $m_j$ le rang `R.m` et $\eta_j$ la valeur `etaSz`. Le théorème `test28` établit l’équivalence entre les deux propositions suivantes.

1. Tous les indices $i$ à cette abscisse admettent un calibrage `Param28` de constante $C$ et de paramètre $C_{sz}$.
2. $C_{sz}\ge 0$, $\Delta_j\in\mathbb N$ et $\eta_j=m_j h$ pour un entier naturel $h$.

## Pourquoi un indice suffit

La famille partage une même échelle et les mêmes paramètres de rang à abscisse fixée. L’identité de l’échelle donne celle des valeurs de division après simplification par le facteur strictement positif qui les multiplie. Le partage de la hauteur et du rang transporte la seconde identité. Les deux entiers ainsi obtenus alimentent toutes les récurrences à cette abscisse.

Pour le sens inverse, on prend le calibrage à l’indice choisi. Ses identités fournissent les deux entiers. La condition de signe se lit sur le mot distingué. Le rang $m_j$ est positif, de sorte que les parties entières de $\Delta_j$ et de $\eta_j/m_j$ donnent un test sans choix auxiliaire.

## Conséquence numérique

Pour chaque mot, `hauteur28` restitue la hauteur enregistrée. Dans la notation de la formalisation, `borne28` majore le membre droit de la récurrence par

$$
\mathrm{MAIN}(u)+60C\,|TT|\,a\,L_a+60C\,m(B_0+N_c)\,x^{2\varepsilon}.
$$

Cette majoration du membre droit laisse à démontrer que la hauteur lui est inférieure ou égale. Les faits numériques nécessaires à `Param28` sont construits sous le critère ci-dessus. Il reste à obtenir les données géométriques, les chaînes et leurs estimations locales sur les mêmes lignes, et à vérifier le raccord natif à `HypsAlt`.

Les contrôles d’axiomes de `paramFam28`, `commun28`, `test28`, `surFamille28`, `calibre28`, `hauteur28` et `borne28` ne mentionnent que `propext`, `Classical.choice` et `Quot.sound`. Les modules locaux s’appuient sur des extraits de la formalisation d’Alpöge et Claude, révision `ab0b7522`.

[Étape précédente sur les colonnes et les réseaux](Colonnes-et-identifications-26-decembre.md)
