# H1, H4 et H9 — Conditions suffisantes à chaque point

**CYRILUMI · 25 décembre 2026 · Note de raccord**

Cyril Szymanski avec ChatGPT et Codex. Les théorèmes de représentation, la règle de division, les échelles et les notations viennent de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Les liens ci-dessous renvoient à cette version.

La [réduction de phase V](H3-H4-H9-credit.md) utilise deux niveaux de contrôle. Pour tous les points de la famille à partir d’un seuil, elle demande la division ordinaire. Dans la fenêtre de paramètres où intervient la comparaison spectrale, elle demande aussi que le déficit puisse être compensé sur les translatés du modèle.

Cette note donne un jeu de conditions suffisant pour les deux contrôles. **Il reste à réaliser ces conditions simultanément dans les familles.**

## 1. D’où vient la comparaison de rang ?

Dans le [transport par les images](H1-H9-degres-quotients.md), on demandait $N d_0\le(1+\beta)d_1$. Les rangs réels $d_0,d_1$ sont ceux du réseau de base et du réseau de lignes. Voici comment déduire cette inégalité d’une comparaison des multiplicités par bloc.

Notons $p_0,p_1$ les projecteurs des deux niveaux et $e_s$ les projecteurs centraux. On suppose les identités de reconstruction et de commutation du [module de représentation](CyrilumiCouvre.lean) et des identifications injectives ayant pour images les deux espaces projetés. Le produit $p_i e_s$ est idempotent. Comme la trace d’un projecteur est son rang et que $\sum_s p_i e_s=p_i$, les rangs s’additionnent. Posons $a_s=\operatorname{rang}_K(p_0e_s)$. L’[identité de rang des blocs](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/MemSpanOfSmulMem.lean) donne

$$
d_0=[K:\mathbb Q]\sum_s a_s,\qquad
d_1=[K:\mathbb Q]\sum_s n_s a_s.
$$

Supposons $n_*\ge0$, $0\le\delta\le1/3$ et $(1-\delta)n_*\le n_s\le(1+\delta)n_*$. Avec $N=\lfloor(1+\delta)n_*\rfloor$, on a $n_s\le N$ et

$$
N\le (1+\delta)n_*\le (1+3\delta)(1-\delta)n_*\le (1+3\delta)n_s.
$$

La somme pondérée par les $a_s$ donne l’inégalité cherchée avec $\beta=3\delta$. Une hypothèse séparée sur le rapport global des rangs est donc superflue sous ces hypothèses. Les modules [CyrilumiRangBlocs.lean](CyrilumiRangBlocs.lean) et [CyrilumiPresqueConstant.lean](CyrilumiPresqueConstant.lean) vérifient les deux étapes.

## 2. Un montant commun pour tous les mots

Soient $\mu_A$ la moyenne **du dual** de la base et $\mu$ celle du dual du réseau de lignes. Notons $E_A$ et $E_L$ les excès moyens des réseaux initiaux. Pour un seuil $t$, supposons que la comparaison précédente s’applique au réseau de lignes des données de division, avec les inclusions intégrales, les identifications de métriques et la hauteur $H$ de la note précédente. Si

$$
t+\mu_A\le Q,\qquad H\le4\Lambda,\qquad
3\delta Q\le1,\qquad (1+3\delta)E_A(t)\le24\Lambda,
$$

le lemme `passage_at` donne

$$
\mu+E_L(t-H)\le p,\qquad p=\mu_A+1+28\Lambda.
\tag{1}
$$

Le calcul a lieu sur le réseau de lignes lui-même. Une seule égalité des moyennes entre deux réseaux ne donnerait pas cette identification.

## 3. Comment insérer le montant dans la division ?

Pour un mot fixé, écrivons $w$ pour la somme pondérée de la [règle de division](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean#L131-L134), $e$ pour le plafond de son erreur de base et $\ell$ pour la perte de passage autorisée. Avec la hauteur auxiliaire $h$ et le second membre $J$, la règle donne, pour tous réels $c,v,f,a,b$,

$$
(c\le v+a,\quad v\le w+2f+b,\quad a\le\ell,\quad b\le e)
\Longrightarrow c+h-2f\le J.
$$

Cette règle équivaut à $w+e+\ell+h\le J$. Pour le sens direct, prendre $v=w+e$, $f=0$, $a=\ell$, $b=e$ et $c=v+\ell$. Le sens réciproque résulte de l’addition des inégalités.

Supposons $\ell=1+C_0 m\lambda_0$, $C_0\ge28$, $m\ge1$, $0\le\lambda_0$, $\Lambda\le\lambda_0$ et

$$
\mu_A-\kappa\le w+\mathrm{Fo}+e.
$$

Avec $h-\kappa=h_u$ et $J\le\mathrm{MAIN}_u+\mathrm{erreurs}_u$, on obtient

$$
p\le \mathrm{MAIN}_u+\mathrm{erreurs}_u-h_u+\mathrm{Fo}=L_u.
\tag{2}
$$

Cette dernière étape est `limit_of_record`. Les paramètres du calcul auxiliaire peuvent varier d’un mot à l’autre sous réserve de conserver le même $p$.

**Vérification des signes et du facteur deux.** L’[estimation de la base](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/IndefUse.lean#L271-L287) donne une majoration de $\mu_A$ avec $+\kappa$ et le double de la somme locale. L’[identité sur les places](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/SmallTies.lean#L49-L51) identifie ce double à $\mathrm{Fo}$. On ajoute ensuite les [deux estimations de la somme principale et des erreurs](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean#L85-L89). Le lemme `base_of_parts` formalise cette addition. Le [raccord au mot effectif](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L191-L199) utilise $2\,\mathrm{FoOfR}=\mathrm{Fo}$ et $h-\kappa=h_u$.

## 4. Ce que la fenêtre ajoute

Pour tout point, la positivité de $E_L$ donne déjà $\mu\le p\le L_u$ pour chaque mot. On retrouve la division ordinaire.

Dans la fenêtre, il suffit d’un mot $i$ tel que

$$
\mu_i-h_i-R\le H-t,\qquad R=x^{C_H}b.
$$

Avec $d=H-t$, l’excès $E_L(t-H)$ vaut exactement le coût $Z(d)$ du quotient dual. Les inégalités (1) et (2) donnent alors la [condition à deux minima](CyrilumiMots.lean).

Pour $t=x^A b-\kappa$, le module [CyrilumiPortee.lean](CyrilumiPortee.lean) montre comment obtenir cette portée à un point de la famille. On pose

$$
E=\max\{E_b,E_c,\max(A,1)+1,\ 9(\max(C_t,5)+3)+1\}.
$$

Sous les conditions de taille et de pente indiquées dans `at_word`, les quatre composantes du majorant de $\mu_i-h_i-\kappa$ sont chacune au plus $W=x^E b$. Le terme de rang est majoré par $x^8 b$ à partir des hypothèses de taille. Les trois autres estimations sont demandées au mot choisi. Pour $x\ge5$, $H\ge0$ et $C_H\ge E+1$, on a $4W+x^A b\le5W\le R$. On applique le lemme avec son paramètre de plancher égal à $\mu_i-h_i$ lui-même. Cette utilisation ne requiert aucune connaissance préalable du plancher déplacé.

## 5. Contrôle et limites

Dans [CyrilumiLiaison.lean](CyrilumiLiaison.lean), `ordinary_of_passage` fournit la conclusion hors fenêtre, `step_of_passage` et `step_at_word` fournissent le contrôle supplémentaire. La règle de la section 3 est formalisée sous forme scalaire. Le module ne construit pas les enregistrements de la preuve longue. En particulier, [la structure d’origine](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/PairingConditionOfInverseMatrixIdentity.lean#L239-L256) contient déjà la condition `fun0`. Il faudra extraire les données de base en amont pour éviter de réintroduire cette hypothèse.

Le théorème de travail sur les familles conserve aussi les six clauses géométriques et arithmétiques distinctes de la division ordinaire. Les conditions de niveau de H4 et les autres entrées de la [réduction de phase V](H3-H4-H9-credit.md) restent à établir. Déduire ici une implication ne prouve pas l’existence de telles familles.

Le [journal de contrôle, section 4](CONTROLE-CREDIT.md) donne les signatures des conditions sur les points et les familles et le résultat du [second parcours des dépendances](AuditLocal.lean). La preuve de travail accepte (1), les données du calcul de division et la portée comme hypothèses. Les lemmes qui aident à les obtenir ne prouvent pas qu’elles sont satisfaites dans une famille.

### Reproduire les modules publics

Sous Lean 4.33.1, préparer les dépendances indiquées dans la [note sur les réseaux](H1-H9-degres-quotients.md) et compiler [CyrilumiMots](CyrilumiMots.lean). Compiler dans l’ordre les modules ci-dessous et rejouer chaque module avec `leanchecker --verbose` suivi de son nom sans extension. Les vérifications locales chargent les dépendances déjà compilées.

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiRangBlocs.olean CyrilumiRangBlocs.lean
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPresqueConstant.olean CyrilumiPresqueConstant.lean
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPortee.olean CyrilumiPortee.lean
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiLiaison.olean CyrilumiLiaison.lean
```
