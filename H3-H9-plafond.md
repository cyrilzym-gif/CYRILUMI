# H3 et H9 — Quel montant commun peut-on conserver dans la division ?

**CYRILUMI · 25 décembre 2026 · Critère exact pour un calcul conditionnel**

Cyril Szymanski avec ChatGPT et Codex. Cette note poursuit le [calcul de compensation](H1-H3-H9-compensation.md) et emploie les notations de la [phase V](https://doi.org/10.5281/zenodo.24564850). Les données arithmétiques de référence sont celles du [développement d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). La dernière interpolation est celle de la note précédente, d’après twinheterodox, *Three simplifications in the Alpöge–Claude argument for Dirichlet GRH*, proposition 2.1.

**Question.** Quand on augmente le montant dans l’inégalité de division, le déficit à couvrir augmente lui aussi. Faut-il essayer plusieurs montants ? Pour les profils de pentes et un décalage identique dans tous les mots, un seul essai suffit. Le montant maximal autorisé minimise le reste à couvrir.

[Neuf lemmes Lean](CyrilumiPlafond.lean) · [Contrôles numériques](controle_plafond.js) · [Preuve de la compensation utilisée en conclusion](CyrilumiCompensation.lean)

## 1. Le montant maximal

Fixons un translaté. Le profil $C$ du dual a des poids positifs ou nuls de somme un. Écrivons

$$
\mu=\mathbb E C,\qquad F_C(t)=\mathbb E(t-C)_+,\qquad E_C(t)=\mathbb E(C-t)_+.
$$

On garde les erreurs et les hauteurs initiales fixes. Pour chaque mot $u$, l’inégalité de division renforcée s’écrit $p\le L_u$, avec

$$
L_u=\mathrm{MAIN}_u+\mathrm{erreurs}_u-h_u+\mathrm{Fo},\qquad S=\min_u L_u.
$$

Le minimum est atteint pour une famille finie non vide. Le réel $p$ remplace numériquement $\mu$ dans le calcul de division, la marge vaut $z=p-\mu$. Posons

$$
B=\mathrm{Ga}-\mathrm{Main}-K_0-\mathrm{MLo},\qquad R>0.
$$

Le plancher initial vaut $B+\mu$, le plancher déplacé vaut $B+p$. La condition utilisée par le lemme de compensation est $F_C(B+p-R)\le p-\mu$.

**Proposition.** Les quatre conditions suivantes sont équivalentes. Le profil $X_1=-C$ est obtenu par changement de signe, à l’ordre des pentes près.

1. Il existe un $p\ge\mu$ autorisé pour chaque mot tel que $F_C(B+p-R)\le p-\mu$.
2. On a $F_C(B+S-R)\le S-\mu$.
3. On a $E_C(B+S-R)\le R-B$.
4. Sur le profil initial des lignes, $F_{X_1}(R-B-S)\le R-B$.

**Démonstration.** Pour tout réel $p$, le reste signé vaut exactement

$$
r(p)=\mu+F_C(B+p-R)-p=B-R+E_C(B+p-R).
$$

La fonction $E_C$ est décroissante au sens large. Donc $r(S)\le r(p)$ dès que $p\le S$. La première condition implique la deuxième. Réciproquement, la deuxième entraîne $S\ge\mu$ par positivité du déficit. On prend $p=S$. L’identité du reste donne la troisième condition et le changement de signe donne la quatrième. Si $S<\mu$, toutes échouent. Lorsque $S\ge\mu$, la plus petite perte non négative dans ce calcul vaut $(B-R+E_C(B+S-R))_+$.

La proposition est formalisée par `best_price`, `residual_anti` et `primal_test`. Elle est exacte pour la condition de paiement du déficit. D’autres estimations spectrales peuvent encore apporter une marge lorsque ce test échoue.

## 2. Comparaison avec le seuil fourni par un mot

Supposons que l’étape arithmétique permette de déduire $B+S\le\mu_u-h_u$ pour chaque mot. Écrivons $m=\min_u(\mu_u-h_u)$, où $\mu_u$ est la pente moyenne de la source associée au mot. L’existence d’un seuil $d$ vérifiant simultanément

$$
m\le d+R,\qquad \mu+F_C(d)\le S
$$

équivaut à $\mu+F_C(m-R)\le S$. Cela suit de la monotonie de $F_C$ et du choix $d=m-R$. Le lemme `word_test` vérifie cette équivalence. Comme $B+S\le m$, cette condition suffit pour la proposition. Elle peut être plus forte.

**Exemple.** Prenons $C=(-2,0,2)$ avec poids égaux, $B=1$, $S=1$, $R=2$ et $m=3$. La marge autorisée vaut $1$.

| Seuil utilisé | Déficit moyen | Marge suffisante |
|---|---:|:---:|
| $B+S-R=0$ | $2/3$ | Oui |
| $m-R=1$ | $4/3$ | Non |

Cet exemple sépare les deux tests numériques. Il ne démontre aucune propriété de réalisation des réseaux arithmétiques.

## 3. Une condition suffisante sur la base

Si la comparaison de H1 donne $\Pr(X_1<t-H)\le(1+\beta)\Pr(X_0<t)$ pour tout $t$, l’intégration jusqu’au seuil $H+R-B-S$ donne

$$
F_{X_1}(R-B-S)\le(1+\beta)F_{X_0}(H+R-B-S).
$$

Il suffit que le membre de droite soit au plus $R-B$. Le lemme `base_test` effectue cette réduction. En pratique, toute borne inférieure certifiée $A\le S$ peut servir au lieu de $S$ pour ce test suffisant. Il faut alors établir la comparaison de rang au plancher que l’on emploie.

## 4. Conclusion conditionnelle et limites

Après recentrage de H3 au niveau $B+S$, supposons que le profil ajusté $X$ ait masse un, moyenne $B+S$ et plafond $B+S+U$, avec $U\ge0$. Supposons aussi

$$
\Pr(C<t)\le\eta+8\Pr(X<t)\qquad (B+S-R<t\le B+S+U).
$$

Le lemme `close_at_price` utilise la quatrième condition et la compensation de la note précédente. Il donne

$$
(U+R)(B-\eta R)\le 8RU.
$$

Il reste à établir ces hypothèses dans les familles visées. En particulier, le test implique déjà $B\le R$. Il serait circulaire de le justifier à partir de la borne finale recherchée sur $B$. Le critère fournit une condition vérifiable sur un profil donné et isole l’estimation uniforme à obtenir. Il n’établit ni cette estimation ni l’hypothèse de Riemann.

## 5. Reproduction

Avec Lean 4.33.1, compiler d’abord les trois modules indiqués dans la [note précédente](H1-H3-H9-compensation.md), le dossier de travail figurant dans `LEAN_PATH`. Exécuter ensuite

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPlafond.olean CyrilumiPlafond.lean
leanchecker --verbose CyrilumiPlafond
node controle_plafond.js
```

La compilation et la relecture par `leanchecker` se terminent avec le code 0. Les neuf contrôles d’axiomes indiquent uniquement `propext`, `Classical.choice` et `Quot.sound`.

Le script teste 125 profils synthétiques de un à quatre éléments, avec répétitions et poids égaux. Les produits croisés restent des entiers exacts. Sur 13 125 combinaisons de profils et paramètres, 6 210 ont un intervalle vide, 6 245 admettent une solution et 670 ont un intervalle non vide avec reste minimal strictement positif. La recherche parcourt 47 775 points. Sur 39 375 choix d’un majorant $m$ parmi $B+S$, $B+S+1$, $B+S+2$, le test au plafond réussit et celui par mot échoue dans 2 881 cas. Ces proportions décrivent exclusivement la grille choisie.
