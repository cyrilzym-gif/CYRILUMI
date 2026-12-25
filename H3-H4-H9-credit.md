# H3, H4 et H9 — La division renforcée dans le modèle de la phase V

**CYRILUMI · 25 décembre 2026 · Réduction conditionnelle contrôlée dans Lean**

Cyril Szymanski avec ChatGPT et Codex. Le modèle et les théorèmes de référence viennent de la [formalisation d’Alpöge et Claude, version ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). La [phase V](https://doi.org/10.5281/zenodo.24564850) fournit le recentrage des hauteurs. La forme de la perte $UR/(U+R)$ reprend l’interpolation de twinheterodox, *Three simplifications in the Alpöge–Claude argument for Dirichlet GRH*, proposition 2.1.

**Résultat.** La [compensation obtenue sur des profils pondérés](H1-H3-H9-compensation.md) fonctionne dans le modèle de la phase V, avec le coût du quotient des données de lignes. La division doit conserver une marge pour chaque mot. Un seul mot peut alors suffire à garantir que le seuil est atteint. Le contrôle final reste une implication dont les hypothèses arithmétiques sont détaillées dans le [journal](CONTROLE-CREDIT.md).

## 1. Les deux mots à chercher

Fixons un translaté. Notons $L$ le réseau de lignes, $\mu$ la pente moyenne normalisée de son dual et $Z(d)$ la moyenne des $(d-C_j)_+$ pour les pentes $C_j$ du dual. On utilise le rang entier au dénominateur. Pour chaque mot $u$, posons

$$
m_u=\mu_u-h_u,\quad
L_u=\mathrm{MAIN}_u+\mathrm{erreurs}_u-h_u+\mathrm{Fo},\quad
m_*=\min_u m_u,\quad S=\min_u L_u.
$$

La hauteur $h_u$ dans ces expressions est la hauteur initiale. Le premier minimum dépend du réseau source. Le second dépend du second membre de division. Ils sont atteints puisque les mots forment un ensemble fini non vide. Ils peuvent être réalisés par des mots différents.

Pour $R=x^{C_H}b$, la condition supplémentaire de la nouvelle réduction est

$$
\exists d,\qquad (\exists i,\ m_i\le d+R)\quad\text{et}\quad
(\forall j,\ \mu+Z(d)\le L_j).
\tag{1}
$$

Le coût $Z$ est croissant au sens large. Tout seuil admissible est au moins $m_*-R$. Le choix le moins coûteux donne donc l’équivalence

$$
\boxed{(1)\iff \mu+Z(m_*-R)\le S.}
\tag{2}
$$

Pour un réseau plein de rang réel $n>0$, posons $g=g_K$, $a=(R-m_*-g)/2$ et $P_*=\operatorname{HN}_L(a)$. La [dualité du coût](H9-primal.md) donne une inégalité sur un seul cran,

$$
2\bigl(\deg(P_*)-\deg(L)\bigr)+(m_*+g-R)\operatorname{rk}(P_*)\le (S+g)n.
\tag{3}
$$

On peut remplacer $P_*$ par tous les sous-réseaux saturés. C’est une conséquence de la maximalité de $\deg(P)-a\operatorname{rk}(P)$ au cran $P_*$. Le module [CyrilumiMots.lean](CyrilumiMots.lean) vérifie (2), (3) et cette dernière équivalence. La version `StepCheck` conserve la division par le rang et la pente du dual. Cette forme couvre aussi le rang zéro avec la convention de Lean.

**Exemple pour séparer les deux minima.** Prenons $R=2$, deux mots donnant $(m_u,L_u)=(2,4)$ et $(5,1)$, et un profil dual $C=(-2,0,2)$ de moyenne nulle. Le premier mot fixe le seuil zéro, le second donne le plafond un. Le coût vaut $2/3$, donc le test réussit. Employer le deuxième mot aussi pour le seuil donnerait $Z(3)=3$ et conduirait à rejeter cet exemple. Il s’agit d’un profil numérique.

La condition (1) est une voie suffisante pour payer le déficit dans la preuve. Le [critère au plafond](H3-H9-plafond.md), qui utilise directement le plancher déplacé, peut être plus souple. L’équivalence (2) concerne exactement (1).

## 2. Où intervient H4 ?

Pour le translaté fixé, posons $K_\star=K_0+\mathrm{MLo}$ et $B=\mathrm{Ga}-\mathrm{Main}-K_\star$. Soit $z$ la marge conservée dans chaque inégalité de division. On modifie uniquement le champ numérique de pente moyenne du dual dans l’enregistrement de calcul. Sa valeur devient $\mu+z$. Les réseaux, leurs métriques, les hauteurs initiales et la fonction de coût restent les mêmes.

Le modèle emploie la minoration et la majoration de niveau de H4, les estimations de pente, la comparaison des exposants et les pertes. L’application du calcul arithmétique à cet enregistrement donne pour chaque mot

$$
q^*=B+\mu+z\le\mu_u-h_u,\qquad \mu_{\max,u}-\mu_u\le U.
$$

La première inégalité justifie le recentrage de H3 à $h'_u=\mu_u-q^*$. La seconde fournit la dispersion intrinsèque $U$. Dans (1), prenons $z=Z(d)$. Le mot $i$ donne alors $q^*-R\le m_i-R\le d$. Le coût résiduel au seuil $q^*-R$ vaut donc au plus $z$.

## 3. Ce que donne le transfert spectral

Sous les conditions de rang, de réseau, de hauteur, de matrice et de petitesse spectrale du [journal de contrôle](CONTROLE-CREDIT.md), le calcul utilise une largeur $U+R$ et un coefficient $R/(U+R)$. La soustraction de $z$ compense le coût résiduel. Il vient, pour chaque translaté,

$$
\mathrm{ASK}-\mathrm{Main}
\le K_0+\mathrm{LoP}+\mathrm{MLo}+8\frac{UR}{U+R}+12b.
$$

Le théorème local `model_price_m7` accepte toute marge dont on peut prouver le paiement après le calcul du plancher. Sa spécialisation `model_credit_m7` applique (1). L’estimation est ponctuelle. La [réduction antérieure](REDUCTION-CONDITIONNELLE.md) utilisait un budget moyen sur les translatés. Ici, la difficulté passe dans la division renforcée et la portée du seuil. Aucune implication générale entre les deux jeux d’hypothèses n’est revendiquée.

## 4. Jusqu’où va le contrôle ?

Le théorème local `steps_iff` remplace dans les familles le choix d’un seuil par le test du cran de la section 1. Les autres hypothèses demeurent, notamment les clauses de division ordinaires pour les points requis et les conditions uniformes sur les mêmes paramètres. Le théorème `rh_of_steps` en déduit une implication vers l’hypothèse de Riemann.

Le [script de contrôle](AuditCredit.lean) parcourt séparément la réduction `rh_of_design` via la condition (1). Il rencontre le calcul arithmétique, le recentrage, le quotient, la comparaison spectrale, la condition de niveau à deux bornes et la conclusion par la région sans zéros. Les déclarations `LinkDIV`, `CountF`, `Mod.data_HHBound` et `frameMean` sont absentes du second parcours décrit dans le journal. Ce résultat porte sur les déclarations nommées dans le périmètre inspecté. Il ne garantit pas que les constructions arithmétiques futures soient indépendantes de toute majoration antérieure.

**Ce qui reste ouvert dans cette voie.** Il faut construire des familles ayant simultanément les paramètres requis, les estimations de niveau de H4, les contrôles de division et le test (2) ou un critère suffisant. Les implications vérifiées n’apportent pas ces témoins. Le présent contrôle local ne constitue ni une preuve complète de l’hypothèse de Riemann par CYRILUMI ni une validation externe.

## 5. Reproduction

Le calcul des deux minima est public. Compiler [CyrilumiPlafondLignes](CyrilumiPlafondLignes.lean) et ses dépendances selon la [note sur les degrés](H1-H9-degres-quotients.md), puis lancer dans le même environnement Lean 4.33.1

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiMots.olean CyrilumiMots.lean
leanchecker --verbose CyrilumiMots
```

Les réductions sur les familles nécessitent aussi les adaptations locales de la phase V et de la preuve longue. Les [signatures, conditions et résultats des contrôles](CONTROLE-CREDIT.md) décrivent cette dépendance.
