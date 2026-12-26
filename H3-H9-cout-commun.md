# H3 et H9 — Un coût commun sur le réseau de base

**CYRILUMI · 26 décembre 2026 · Résultat conditionnel**

Cyril Szymanski avec ChatGPT et Codex. Les réseaux, leur normalisation et les données de famille sont ceux de la [formalisation d’Alpöge et Claude, révision ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Cette note prolonge le [passage par doubles classes](H3-H9-classes.md).

## 1. Ce qui change

Pour un même réseau hermitien de base $P$, notons $\mu_P^\vee$ la pente moyenne de son dual, $\lambda_i$ les pentes normalisées et $r$ le rang utilisé pour leur moyenne. Pour un seuil $t$, posons

$$
E_P(t)=\frac{1}{r}\sum_i(\lambda_i-t)_+,\qquad
J_P(t)=\mu_P^\vee+E_P(t).
$$

Le nouveau calcul emploie directement $J_P(t)$. La [preuve Lean](CyrilumiCoutCommun.lean) donne, simultanément pour tous les seuils du même réseau,

$$
t+J_P(t)=\frac{1}{r}\sum_i(t-\lambda_i)_+.
$$

En effet, $\mu_P^\vee$ est l’opposé de la moyenne des pentes et la différence des deux parties positives vaut $\lambda_i-t$. Ainsi **le coût $J_P$ décroît au sens large tandis que la quantité $t+J_P(t)$ croît au sens large**. Les deux expressions ne peuvent pas être évaluées sur des réseaux indépendants.

## 2. Transport et prix

Soient $B$ le réseau d’arrivée, $\Lambda=\log |G|$, $\delta$ la dispersion relative des multiplicités et $Q\ge1$ une réserve. On garde toutes les conditions de représentation, de métrique et d’intégralité de [ClassMaps](CyrilumiDivisionClasses.lean), dont $3\delta Q\le1$, ainsi que la régularité du côté de base et la plénitude du réseau d’arrivée. La condition supplémentaire porte sur le déficit moyen

$$
t+J_P(t)\le Q.
$$

Le théorème [class_constant](CyrilumiMargeClasses.lean) accepte comme paramètre intermédiaire $t+\mu_P^\vee$. Sa conclusion s’écrit

$$
\begin{aligned}
\mu_B^\vee+E_B(t-\Lambda)
&\le \mu_P^\vee+\Lambda+3\delta(t+\mu_P^\vee)+(1+3\delta)E_P(t)\\
&=J_P(t)+\Lambda+3\delta(t+J_P(t))\\
&\le J_P(t)+1+\Lambda.
\end{aligned}
$$

Le dernier passage utilise la positivité de $\delta$. C’est le contenu de **passage_joint_cost**. Pour chaque mot $j$ de limite $L_j$, il suffit donc de vérifier

$$
J_P(t)+1+\Lambda\le L_j.
$$

Les anciennes estimations $\mu_P^\vee\le B_{\rm dir}$, $E_P(t)\le27\Lambda$ et $B_{\rm dir}+1+28\Lambda\le L_j$ impliquent cette dernière inégalité. La comparaison concerne le prix. Les hypothèses de transfert restent à vérifier à la réserve choisie.

## 3. Exemple numérique

Considérons le profil à une seule pente $28\Lambda$ avec $\Lambda>0$ et $t=0$. Alors $\mu_P^\vee=-28\Lambda$, $E_P(0)=28\Lambda$, $J_P(0)=0$ et le déficit moyen est nul. La nouvelle comparaison de prix passe dès que $L_j\ge1+\Lambda$, alors que l’ancien plafond séparé sur l’excès échoue. Cet exemple porte sur un profil numérique. Il ne construit aucune donnée de niveau.

## 4. Deux estimations uniformes dans la famille

Pour toute famille du type **FamP** et tout exposant réel fixé $A$, le [calcul d’échelle](CyrilumiEchelleCommune.lean) donne un même seuil $x_0$ au-delà duquel, pour tout indice $i$,

$$
x^A b\le b^2,\qquad 28\log|G|\le b,\qquad b=\exp(x^\varepsilon).
$$

La preuve majore le cardinal des groupes linéaires par celui des espaces de matrices. Les bornes de taille donnent $\log |G|\le8x^{16}$. Pour $x\ge224$ il suffit alors de comparer $x^{17}$ et $x^A$ à $b$. L’exposant $\varepsilon$ est strictement positif et le seuil peut dépendre de la famille et de $A$. La preuve ne demande aucune estimation de pente.

## 5. Portée et contrôle

Le prix commun reste à majorer pour les données arithmétiques effectives. La réalisation du transfert et les conditions de volume de H4 restent nécessaires dans la même famille. Il n’en résulte aucune démonstration inconditionnelle de l’hypothèse de Riemann par cette voie.

Les deux modules ont été compilés sous Lean 4.33.1 sur les dépendances précompilées du [passage par classes](CONTROLE-CLASSES.md). Le [journal de compilation](CONTROLE-COUT-COMMUN.md) contient les dix relevés d’axiomes. Il omet les avertissements de style.

