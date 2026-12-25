# H3 et H9 — Un seuil commun obtenu à partir des estimations de famille

**CYRILUMI · 25 décembre 2026 · Résultat conditionnel**

Cyril Szymanski avec ChatGPT et Codex. Les données, les estimations de hauteur et les bornes sur les termes de jauge proviennent de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). La [phase V de CYRILUMI](https://doi.org/10.5281/zenodo.24564850) fournit le cadre du recentrage.

**Question.** Dans le [test des deux minima](H3-H4-H9-credit.md), il faut que la marge disponible paie le quotient au seuil choisi et qu’au moins un mot atteigne ce seuil, à $R$ près. Peut-on déduire cette seconde condition des estimations déjà utilisées en amont ?

**Réponse.** Oui, pour le seuil de la section 2, sous les hypothèses précises de la section 1. Tous les mots conviennent alors. Le prix à payer peut augmenter par rapport au minimum exact. Ce calcul ne donne pas la marge de division.

## 1. Majorer la source

On fixe une famille, une constante d’erreur $C$ et un point $i$ de paramètre $x$ suffisamment grand. Les données au point sont notées sans indice. Soient

$$
P=\max(C_t,5)+3,\qquad
W=x^{9P+1}b,\qquad
\kappa=\operatorname{meanE}(\log\mathrm{kapR}),\qquad
m_u=\mu_u-h_u .
$$

Le résultat utilise les quatre conditions de famille $\mathrm{TuSize}$, $\mathrm{SlopesMF}$, $\mathrm{SlopesNF}$ et $\mathrm{LatF}$. Il utilise aussi l’inégalité d’erreur locale de division au point, celle qui figure à la fin de `SixPieces` dans le [journal précédent](CONTROLE-CREDIT.md). La condition $\mathrm{TuSize}$ est explicite dans ce résultat. Elle ne figurait pas comme champ séparé dans `pointFamilies`.

Pour **tout** mot $u$, on obtient

$$
m_u-\kappa\le 6W.
\tag{1}
$$

Le seuil à partir duquel l’énoncé vaut est uniforme en $i$ et en $u$. Il peut dépendre de la famille et de $C$. Voici la décomposition. La comparaison de la pente moyenne à la pente maximale du réseau source et la majoration de celle-ci donnent

$$
m_u-\kappa\le
\mu_{\max,0,u}+\mathrm{Ga}+\mathrm{Fo}-\mathrm{Ee}_u
+C_N m B_0-(h_u+\kappa).
$$

Chaque terme du tableau admet le majorant $W$. Ici $m$ désigne le paramètre de rang, distinct de $m_u$.

| Terme | Borne utilisée | Origine |
|---|---|---|
| $\mu_{\max,0,u}$ | $x^{3P+1}b$ | Pentes de la base et tailles de la famille |
| $\mathrm{Ga}$ | $x^{4P+1}b$ | [ga_pow](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/HookProducts/CardLiftsEq.lean#L272) |
| $\mathrm{Fo}$ | $W$ | [fo_pow](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/HookProducts/LwPNonneg.lean#L250) |
| $-\mathrm{Ee}_u$ | $C m B_0\le x^8b$ | Clause d’erreur locale, puis [rank_cost](CyrilumiPortee.lean) |
| $C_N m B_0$ | $x^8 b$ | [rank_cost](CyrilumiPortee.lean) |
| $-(h_u+\kappa)$ | $W$ | [hExpl6_lower_pow](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean#L1056) et identification de $h_u$ |

Pour la première ligne, si $s$ est le polynôme de taille `szPol`, la borne de pente est au plus $C_M\lvert TT\rvert\, a\,\mathrm{La}$. Les trois facteurs sont au plus $s$, $s b$ et $4s$ respectivement. Le lemme `bPol_le` s’applique donc avec degré trois et constante $4C_M$.

Pour la quatrième ligne, la quantité de référence de l’erreur locale est positive ou nulle. L’inégalité en valeur absolue minore donc chaque somme locale par $-CB_0$. Il y a $m$ relèvements. En sommant, on obtient la borne recherchée. Cette déduction reprend l’argument de [negEe_le](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/HookProducts/GaugeFormBoundOfUniformSize.lean#L12) avec la clause de division disponible ici.

## 2. Un seuil explicite et son coût

Posons $R=x^{C_H}b$ et

$$
d_{\mathrm{fixe}}=\kappa+6W-R .
$$

D’après (1), $m_u-R\le d_{\mathrm{fixe}}$ pour tout $u$. Le seuil ne demande aucune optimisation sur les mots. Cette conclusion est valable pour tout $C_H$. Soient $Z$ le coût du quotient dual, $\mu$ la moyenne du dual du réseau de lignes et $S$ le plus petit plafond de division. Une condition **suffisante** pour le test sur un cran est alors

$$
\mu+Z(d_{\mathrm{fixe}})\le S.
\tag{2}
$$

En effet, le coût est croissant et le seuil exact est $\min_u m_u-R$. Le passage au seuil fixe peut perdre de l’information. Pour l’illustrer, prenons un profil numérique de pentes $(-1,1)$, un seuil exact de $-1$ et un seuil fixe de $0$. Les deux coûts sont $0$ et $1/2$. Un plafond de $1/4$ accepte le premier et refuse le second. Cet exemple compare les fonctions de coût, sans prétendre réaliser une famille arithmétique.

## 3. Comparaison avec le seuil de la base

La [note sur les points](H1-H4-H9-points.md) utilise $t=x^A b-\kappa$ et un décalage $H\ge0$. Si $x\ge9$ et

$$
C_H\ge\max(A,9P+1)+1 ,
$$

alors $6W+x^A b\le R$ et

$$
\min_u m_u-R\le d_{\mathrm{fixe}}\le -t\le H-t.
$$

Ainsi le prix au seuil fixe est au plus celui du passage déjà étudié, $\mu+E_L(t-H)$, par la dualité des profils. La vérification de ce passage suffirait à payer (2). Le lemme `price_of_passage` vérifie cette dernière implication. Une borne de la pente maximale du réseau de lignes n’intervient pas comme majoration de la source. La condition `LatF` conserve son identité de dualité.

## 4. Deux vérifications arithmétiques séparées

- [CyrilumiIdentification.lean](CyrilumiIdentification.lean) montre comment transporter au réseau de lignes les propriétés d’un plongement donné en coordonnées. Il exige l’égalité des réseaux par l’application linéaire et celle des formes métriques. Une égalité entre pentes moyennes ne suffit pas à ce calcul.
- [CyrilumiPlaces.lean](CyrilumiPlaces.lean) identifie les deux expressions de la ramification, réindexe les relèvements et compare les sommes sur leurs supports. Il retrouve le facteur deux qui donne $\mathrm{Fo}$. On en tire la borne de base sous les trois estimations séparées de moyenne duale, de partie principale et d’erreur. Le module précise les emprunts aux arguments de référence.

Ces deux vérifications servent à préparer le calcul de la marge. Elles ne sont pas des hypothèses cachées de (1) et ne construisent pas les objets arithmétiques associés.

## 5. Contrôle et limites

Les six modules publics contiennent vingt lemmes. Le [journal de vérification](CONTROLE-PORTEE.md) distingue les modules de CYRILUMI et les résultats antérieurs repris dans le calcul.

| Module | Résultat |
|---|---|
| [CyrilumiHauteurs.lean](CyrilumiHauteurs.lean) | Pente de la base, erreur locale et somme de sept majorants |
| [CyrilumiSept.lean](CyrilumiSept.lean) | Borne (1) à partir des deux bornes de jauge et comparaison des seuils |
| [CyrilumiOrigine.lean](CyrilumiOrigine.lean) | Condition suffisante (2) et comparaison des coûts |
| [CyrilumiJauges.lean](CyrilumiJauges.lean) | Application des deux théorèmes de référence aux familles |
| [CyrilumiIdentification.lean](CyrilumiIdentification.lean) | Changement de coordonnées pour le réseau de lignes |
| [CyrilumiPlaces.lean](CyrilumiPlaces.lean) | Ramification, sommes sur les places et borne de la base |

**Ce qui reste à établir.** Le test (2) requiert encore une marge sur chacun des mots. Dans la réduction de travail, on impose cette condition à tous les points de la fenêtre. La division ordinaire reste requise hors de cette fenêtre. Il faut notamment construire les données communes, justifier les estimations de pente et de niveau de H4 et payer (2) avec les mêmes paramètres que ceux du transfert spectral. La conclusion demeure conditionnelle.

## 6. Reproduction

Utiliser Lean 4.33.1 et les dépendances compilées de la version de référence. Préparer [CyrilumiLiaison](CyrilumiLiaison.lean), [CyrilumiLocal](CyrilumiLocal.lean) et leurs dépendances. Dans un répertoire de travail séparé, placer les modules de CYRILUMI et ce répertoire dans `LEAN_PATH` en plus des bibliothèques nécessaires. Le [script d’extraction](extraire_jauges.py) reçoit comme argument le chemin du répertoire `src` de la version ab0b7522. Il vérifie les empreintes des sept sources avant d’écrire le fichier de travail `AmontGa.lean`. Il conserve les corps complets de `CardLiftsEq` et de `LwPNonneg` après les imports et sélectionne les déclarations nécessaires dans les cinq autres sources.

```console
python extraire_jauges.py chemin/vers/riemann-hypothesis/src
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AmontGa.olean AmontGa.lean
```

Compiler ensuite les six modules dans l’ordre du tableau avec les mêmes options en remplaçant le nom du module. Pour contrôler chaque module séparément, utiliser `leanchecker --verbose` suivi du nom sans extension. Pour rejouer ensemble les déclarations locales des sept modules non scindés, lancer

```console
lean --tstack=131072 -j 2 --run RelecturePortee.lean AmontGa CyrilumiHauteurs CyrilumiSept CyrilumiOrigine CyrilumiJauges CyrilumiIdentification CyrilumiPlaces
```

Le [script de relecture](RelecturePortee.lean) utilise le noyau Lean et les imports extérieurs déjà compilés. Le fichier produit par extraction doit être utilisé dans cet environnement séparé, sans charger en même temps les modules originaux qui déclarent les mêmes noms. Les adaptations locales pour la réduction finale ont des dépendances supplémentaires. Les hypothèses et le parcours de cette réduction figurent dans le journal.
