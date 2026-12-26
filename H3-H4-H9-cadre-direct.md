# H3, H4 et H9 sur une seule famille par la voie directe

**CYRILUMI · 26 décembre 2026 · Résultat sous hypothèses**

Cyril Szymanski avec ChatGPT et Codex. On reprend les objets et des résultats de la [formalisation d’Alpöge et Claude, version ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Cette voie complète la [sélection par les réseaux de base](H3-H4-H9-selection-commune.md).

## 1. Résultat et limite

On veut conserver **la même famille, le même exposant et les mêmes points**. Les deux théorèmes principaux sont [keep](CyrilumiSelectionDirecte.lean) et [transmit](CyrilumiTransmission.lean). Le premier se compile avec les seuls imports de référence indiqués dans son en-tête. Le second fait le raccord avec les objets de CYRILUMI.

Sous les entrées de sélection précisées ci-dessous, pour chaque $\varepsilon>0$ assez petit et **chaque système supplémentaire de seuils admissibles** $K$, il existe une famille $F$ et un exposant $H>0$ satisfaisant simultanément les conditions suivantes.

| Donnée conservée | Utilisation |
| --- | --- |
| Appartenance aux classes demandées, **Large**, **ChosenE** avec $C_0=3$, **TuSize**, **DGamSize** | La même construction garde les tailles imposées par $K$. |
| **LinkDIV** avec exposants $2,H$ | Division de référence, comparaison de hauteurs et borne de pente comprises. |
| **CountF** et **LatF** | Comptage de référence avec sa comparaison entre mots, rangs et dualité des réseaux. |
| **LevelPairFCyrilumi**, **DivisionCredit**, **FixedDivision** | Contrôles de CYRILUMI sur cette même famille et aux mêmes exposants. |

À partir d’un seuil commun en $x$, les conditions ponctuelles de référence et les deux annulations décrites ci-dessous coexistent pour tout indice $i$. Le choix de $F$ peut varier avec $\varepsilon$ et $K$.

La preuve utilise des estimations fortes de la voie longue. Elle contourne les conditions suffisantes **ClassMaps** et **PricesOn** de la première sélection. Elle ne les établit pas. En particulier, le coût nul ci-dessous concerne le quotient du réseau cible. Le coût commun du réseau de base de la note précédente est une autre quantité.

## 2. Deux seuils pour le quotient

Fixons un point. Écrivons $m_u=\mu(N_u)-h_u$, $m_*=\min_u m_u$, $s$ la moyenne des $m_u$ pondérée par les rangs, $M$ la pente maximale du réseau de lignes et $R=x^H b$. La condition **LatF** donne la positivité des poids et l’identification de la pente minimale du dual à $-M$. La condition de plénitude vient de **LinkDIV**.

Pour les pentes normalisées $C_j$ du dual, le coût de quotient à la coupure $d$ est la moyenne des $(d-C_j)_+$. Il s’annule dès que $M+d\le 0$. La preuve Lean utilise [quotient_zero_of_fifth](CyrilumiQuotientHN.lean), qui traite aussi la convention de rang nul.

**Coupure par la moyenne.** La borne de référence $s+M\le R$ donne

$$
m_*-R\ \le\ s-R\ \le\ -M.
$$

Le coût s’annule à la fois au minimum décalé et à la moyenne décalée. Le mot réalisant le minimum assure $m_*\le (s-R)+R$. L’inégalité ordinaire suffit donc à tous les mots dans le calcul avec crédit. Voir [zero_at_both et credit](CyrilumiCadreCommun.lean).

**Coupure fixe.** Posons $E=9(\max(C_t,5)+3)+1$. La borne fonctionnelle supplémentaire donne $M+\kappa\le x^A b$. Avec $H\ge 1+\max(A,E)$ et $x\ge 9$,

$$
x^A b+6x^E b\le 7x^{\max(A,E)}b\le x^H b.
$$

Par conséquent $d_{\mathrm{fixe}}=\kappa+6x^E b-x^H b\le -M$. Le coût est encore nul, même hors de la fenêtre. La démonstration de [fixed_from_parts](CyrilumiCadreFixe.lean) utilise uniquement les clauses ordinaires, la borne fonctionnelle, la marge et les données de réseau. Elle n’utilise pas la comparaison de hauteurs entre mots dans cette étape.

Les coupures ne sont pas déclarées égales. Elles s’appliquent aux mêmes réseaux.

## 3. Pourquoi un seul choix suffit

Le théorème **keep** distingue la classe de construction, la classe sur laquelle valent les estimations stables et la classe demandée par le caractère. Il suppose **DesignExists**, les deux passages de classe et l’implication auxiliaire donnant **DIVinN** à partir de **LinkN** et **SmallLevelRankEq** dans la classe du caractère.

Les estimations stables requises sont **LinkN**, **LinkEta**, **LinkIRR**, **SmallLevelRankEq**, la division conditionnelle **LinkDIVt**, les rangs sous **ChosenE**, **LinkS** sous **TuSize**, **CountF** et la borne fonctionnelle **Sharp** sous ses hypothèses de taille et de divisibilité. Le prédicat **Closed** exige qu’une estimation s’applique à toute famille de la classe dès que ses seuils sont respectés.

L’exposant $A=A(\varepsilon,F.\mathrm{cOut})$ peut dépendre de $\varepsilon$ et des constantes extérieures. La première de ces constantes est $C_t$. On peut donc imposer $1+\max(A,E)$ au stade intermédiaire où l’on choisit $H$. La combinaison des contraintes donne un système $T$. Pour un système supplémentaire $K$ quelconque, on appelle la construction **une seule fois** avec $K\vee T$. Le lemme **FamP.large_sup** restitue les deux jeux de contraintes. Les rangs et la plénitude donnent **LatF** par **rrRankF_of** et **latF**.

Cette preuve est plus précise que le simple choix du maximum des seuils en $x$. Elle traite les paramètres qui doivent être fixés avant que la famille existe.

## 4. Ce qui a été vérifié

Le [journal de compilation](CONTROLE-CADRE-DIRECT.md) distingue les quatre modules compilés de l’instanciation arithmétique en amont. Pour la partie CYRILUMI, des dépendances de travail précompilées sont nécessaires, notamment **RaccordMots** et **ReductionCredit**. Le contrôle ne reconstruit pas l’arbre intégral des sources de référence.

**La réalisation des entrées de keep doit être justifiée séparément.** Cette note ne revendique ni une preuve indépendante de la voie longue, ni une nouvelle démonstration complète de l’hypothèse de Riemann.

