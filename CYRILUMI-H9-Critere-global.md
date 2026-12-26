# CYRILUMI · H9 — Les places à vérifier après la moyenne de groupe

**Note de recherche du 25 décembre 2026**  
Cyril Szymanski avec ChatGPT et Codex · Preuve sous hypothèses · Lean 4.33.1

## Résultat

Pour passer du multiplicateur $|H|$ à l’indice d’une intersection, on peut réutiliser les témoins déjà obtenus dans le réseau global. **Le contrôle supplémentaire porte seulement sur les places finies qui divisent l’ordre de l’intersection.** Il est nécessaire et suffisant pour cette inclusion. Si l’intersection est triviale, il est vide.

Ce résultat porte sur un point fixé. L’existence des témoins, leur vérification uniforme et les autres données de la réduction de CYRILUMI demeurent à établir pour les mêmes familles arithmétiques.

## 1. Le critère exact

Soit $K$ un corps de nombres d’anneau des entiers $\mathcal O$. Soient $H_0,H$ deux sous-groupes d’un groupe fini $G$ agissant par $\rho$ sur un espace vectoriel sur $K$. On note $P$ le projecteur associé au caractère d’arrivée $\chi$. Les caractères $\chi_0,\chi$ sont à valeurs dans $\mathcal O^\times$.

Le réseau source $A$ est engendré sur $\mathcal O$ par un ensemble fini $T$. L’application linéaire $J$ envoie l’espace de départ dans la composante de caractère $\chi_0$. L’application linéaire $I$ de l’espace d’arrivée dans l’espace de représentation est injective. On considère le réseau recollé

$$
B=\{v\in K^n\mid \forall \mathfrak p,\ \exists s\in\mathcal O\setminus\mathfrak p,\ sv\in L_{\mathfrak p}\}.
$$

Les $\mathfrak p$ sont les idéaux premiers non nuls de $\mathcal O$. Chaque $L_{\mathfrak p}$ est un sous-module de $K^n$ sur $\mathcal O$.

Choisissons un ensemble fini $S$ rencontrant chaque double classe $HdH_0$. Un représentant $d$ est compatible si $hd=dk$ implique $\chi(h)=\chi_0(k)$ pour $h\in H$ et $k\in H_0$. Posons

$$
C_d=H\cap dH_0d^{-1},\qquad c_d=|C_d|,\qquad
a_d=[H:C_d],\qquad z_{d,x}=P\rho(d)Jx.
$$

Le théorème `global_finite_iff` donne l’équivalence entre les deux assertions suivantes.

1. Pour tout $g\in G$ et tout $x\in A$, il existe $v\in B$ avec $Iv=a_gz_{g,x}$.
2. Pour chaque représentant compatible $d\in S$ et chaque $x\in T$, il existe un témoin $y\in B$ avec $Iy=|H|z_{d,x}$ satisfaisant
   $$
   \forall\mathfrak p\mid(c_d),\quad
   \exists s\in\mathcal O\setminus\mathfrak p,\qquad s(y/c_d)\in L_{\mathfrak p}.
   $$

L’appartenance initiale $y\in B$ fait partie de la deuxième assertion. Si elle est déjà établie, l’injectivité de $I$ permet de reprendre ce même $y$. Le nombre de conditions locales supplémentaires est au plus

$$
|T|\sum_{d\in S\ \mathrm{compatible}}\#\{\mathfrak p\mid(c_d)\}.
$$

La somme compte les idéaux premiers distincts. Le test utilise toujours **le diviseur entier $c_d$**, avec ses multiplicités. Cette borne ne mesure pas le coût d’une vérification d’appartenance.

## 2. Démonstration

**Double classe.** Pour $g=hdk$, la conjugaison par $h$ identifie $C_d$ et $C_g$. Ainsi $a_g=a_d$. Le vecteur $z_{g,x}$ diffère de $z_{d,x}$ par un facteur dans $\mathcal O^\times$. En cas d’incompatibilité, les deux expressions provenant de $hd=dk$ imposent $z_{d,x}=0$. La linéarité puis la stabilité des réseaux par addition et multiplication par les entiers de $K$ étendent les tests des générateurs à $A$.

**Divisibilité.** L’identité $a_dc_d=|H|$ donne $I(c_dv)=Iy$ dès que $Iv=a_dz_{d,x}$. L’injectivité donne $c_dv=y$. Réciproquement, si $y=c_dv$ dans $B$, on peut simplifier $c_d$ dans l’espace vectoriel pour retrouver l’égalité désirée. L’obstruction est donc exactement la classe de $y$ dans $B/c_dB$.

**Localisation.** Si $\mathfrak p\nmid(c_d)$, l’appartenance $y\in B$ donne $s\notin\mathfrak p$ avec $sy\in L_{\mathfrak p}$. Alors $sc_d\notin\mathfrak p$ et $(sc_d)(y/c_d)=sy$. Aux places restantes, la condition de l’assertion 2 est précisément celle du recollement. Il n’y a qu’un nombre fini de telles places puisque $c_d$ est non nul. Cela prouve l’équivalence.

## 3. Deux exemples où l’ancien test réussit

Prenons $K=\mathbb Q$, $G=H=H_0$ cyclique d’ordre deux, les caractères et l’action triviaux, $A=\mathbb Z$, $I=J=P=\mathrm{id}$ et $x=1$. Ici $c_d=2$, $a_d=1$ et $y=2$. Avant localisation, on prend $L_p=\mathbb Z$ sauf en une place $q$ où $L_q=2\mathbb Z$.

| Place modifiée | Réseau recollé $B$ | Ancien témoin $2\in B$ | Test en $2$ pour $y/2=1$ | Conclusion |
|---|---|---|---|---|
| $q=3$ | $\mathbb Z$ | Oui | Réussi | L’indice suffit |
| $q=2$ | $2\mathbb Z$ | Oui | Échoué | L’indice ne suffit pas |

En $3$, le dénominateur $2$ est autorisé. L’inclusion brute $1\in 2\mathbb Z$ échoue pourtant. Cela explique pourquoi les tests effectués avant localisation peuvent demander plus que l’inclusion globale. En $2$, aucun entier impair multiplié par $1$ ne donne un entier pair.

Le script `verifier_rang_un.py` contrôle les deux exemples puis compare, pour $B=m\mathbb Z$, le test $y\in cB$ au contrôle limité aux diviseurs premiers de $c$. Il couvre $1\le m\le20$, $1\le c\le64$ et $y=mt$ avec $-65\le t\le65$. Les 167 680 comparaisons exactes donnent 12 600 réponses positives et 155 080 négatives, sans divergence. Ce contrôle illustre la divisibilité en rang un.

## 4. Portée dans CYRILUMI

Deux chemins formalisés conduisent à la donnée de transfert `ClassMaps` au point considéré.

| Chemin | Données d’intégralité | Théorème Lean |
|---|---|---|
| Par types | Générateurs des réseaux de chaque type et inclusions avant recollement, avec le multiplicateur $a_d$ | `class_maps_of_finite` |
| Global | Générateurs du réseau recollé, anciens témoins globaux pour $\lvert H\rvert$ et vérifications aux places divisant $c_d$ | `class_maps_of_global_tests` |

Le second chemin évite d’imposer les inclusions avant recollement. Le premier demeure utilisable lorsque les générateurs locaux sont plus accessibles. Les autres hypothèses des deux théorèmes, en particulier les identifications des réseaux et des métriques, les multiplicités, la représentation et les bornes sur les paramètres, sont conservées.

Avec $\Lambda=\log |G|$, le passage par classes déjà développé dans CYRILUMI admet comme **hypothèse suffisante** $E_A(t)\le27\Lambda$ pour un plafond de prix $\mu_A+1+28\Lambda$. Le présent critère traite la condition d’intégralité de ce passage. Il n’établit ni la borne d’excès elle-même ni sa validité uniforme. L’ancien seuil de $26\Lambda$ relève d’une autre condition d’intégralité.

**Étape ouverte.** Construire les données sur une même famille, produire les témoins, vérifier les divisibilités résiduelles et les bornes de H3, H4 et H9 pour tous les points requis. La réduction vers l’hypothèse de Riemann reste conditionnelle. Aucune priorité scientifique n’est revendiquée.

## 5. Contrôle et reproduction

Le noyau a accepté les 101 déclarations des 14 modules relus ensemble, dont 36 pour les sept nouveaux modules. Les 15 théorèmes nommés de ce complément ont chacun fait l’objet d’un relevé des axiomes. Les seuls noms signalés sont `propext`, `Classical.choice` et `Quot.sound`. Les 11 281 modules du socle extérieur n’ont pas été rejoués.

L’archive jointe contient les sept modules de la réduction par classes et les sept modules du présent complément, dans l’ordre indiqué par `modules.txt`. Les nouveaux modules commencent par `CyrilumiIndiceFini`. Le journal `RelectureGlobale.txt` retrace la relecture groupée par le noyau Lean. Les dépendances extérieures ont été chargées sous forme précompilée. L’archive est un complément aux sources de [CYRILUMI](https://github.com/cyrilzym-gif/CYRILUMI) et à la [formalisation de référence, révision ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522).

Les fichiers de preuve, les journaux de compilation, le contrôle en rang un et le mode de reproduction sont rassemblés dans l’archive. La relecture porte sur les implications formalisées et laisse leurs hypothèses explicites.
