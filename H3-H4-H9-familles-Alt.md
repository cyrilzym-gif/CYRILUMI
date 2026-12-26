# H3, H4 et H9 sur des intervalles entiers d’une même famille

**CYRILUMI · 26 décembre 2026 · Sélection conditionnelle et raccord à la construction Alt**

Cyril Szymanski avec ChatGPT et Codex. Suite du [cadre direct](H3-H4-H9-cadre-direct.md). Les constructions arithmétiques invoquées sont celles de la [formalisation d’Alpöge et Claude, révision ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Les numéros de lignes renvoient à cette révision.

## 1. Le résultat vérifié dans Lean

Fixons un caractère $\psi$. L’hypothèse précise de [windows](CyrilumiFenetresCommunes.lean) est **Selected** pour la conjonction de **CharacterClass** et de **MassInputs**. Elle contient déjà les estimations de division, de comptage et de réseaux du cadre direct. La section 4 indique comment on cherche à réaliser cette hypothèse.

Il existe alors $\delta>0$ tel que pour chaque $0<\varepsilon\leq\delta$ et chaque système admissible de seuils $K$, on peut fixer **une famille $F$ et trois constantes $H,C_3,C_4$ avant de choisir la hauteur $y$**. On a $H>0$. Pour chaque réel $y$, il existe $Y\geq\max(y,4)$ tel que

$$
[Y,2Y]\subseteq[Y,Y^{3/2}]\subseteq F.\mathrm{Win}.
$$

Pour **tout réel** $x$ du grand intervalle, il existe au moins un indice $i\in F.\mathrm{Ix}(x)$. Pour **chacun** de ces indices on a simultanément les conclusions suivantes.

| Donnée au point $(x,i)$ | Résultat conservé |
| --- | --- |
| Division et pentes, H3 et H9 | **LinkDIV_at** avec $C_3,2,H$, y compris la comparaison des hauteurs et la borne de pente. |
| Comptage, H4 | **Count_at** avec $C_4$, y compris la comparaison entre mots. |
| Réseaux | **Lat_at**, qui apporte les conditions de rang et de dualité employées dans les calculs. |
| Masse | Égalité exacte du volume initial à la masse de référence et minoration **VolumeAtTop**. |
| Quotient du réseau cible | Coût nul aux deux coupures du [cadre direct](H3-H4-H9-cadre-direct.md), celle de la moyenne décalée et la coupure fixe. |

La famille garde aussi **Large** pour $K$, **ChosenE** avec $C_0=3$, **TuSize**, **DGamSize**, **LevelPairFCyrilumi**, **DivisionCredit** et **FixedDivision**. Le caractère, $\varepsilon$ ou $K$ peuvent changer la famille. Seul $Y$ doit être recherché à nouveau quand on éloigne $y$. La preuve ne demande aucune densité positive de la réunion des intervalles.

## 2. Garder les données de masse lors du choix

Une assertion **Closed** impose un système de seuils suffisant pour que la propriété tienne sur toutes les familles admissibles qui le respectent. Supposons que la construction **DesignExists** d’une classe $\mathcal D$ fournisse, avec ses conditions de taille, une famille de la classe $\mathcal C$ sur laquelle vaut cette assertion.

Le lemme [enrich](CyrilumiConservation.lean) renforce la classe construite par une propriété stable $\mathcal X$. On prend le minimum des deux rayons en $\varepsilon$. À $\varepsilon$ fixé, on joint au seuil demandé $K$ le seuil $T$ de $\mathcal X$. Le constructeur appelé en $K\vee T$ donne un témoin. **FamP.large_sup** décompose ses contraintes, la première partie conserve $K$ et la seconde force $\mathcal X$ sur ce même témoin.

Le théorème **retain** applique ensuite le [sélecteur direct](CyrilumiSelectionDirecte.lean). Après développement, les deux opérations n’appellent le constructeur arithmétique qu’une fois, avec $(K\vee T_{\rm direct})\vee T_{\rm masse}$. On ne postule aucune intersection de familles choisies séparément.

## 3. Égalité, puis intervalles non vides

Les deux hypothèses de masse sont **MassRatio₂** et $V(Y_0)=\mathrm{massI}(D,r)$, chacune à partir d’un certain seuil. Au point $D$, la multiplication des rapports successifs de masse donne $\mathrm{massI}(D,r)=M_{\rm ref}(D)$ par **mass_band_product** et **band_of_mass**. Ainsi

$$
V(Y_0)=M_{\rm ref}(D),\qquad (2/3)^f M_{\rm ref}(D)\leq V(Y_0).
$$

La dernière inégalité utilise la positivité du volume et $(2/3)^f\leq1$. Les preuves [exact_at, exact_on et retain_volume](CyrilumiVolumeExact.lean) réunissent les deux seuils et $F.x_1+1$. L’égalité de volume ne fournit à elle seule aucune identification exacte des degrés.

Soient $a$ le seuil commun des estimations ponctuelles et $b$ celui de l’égalité de volume. La propriété **Windows** du caractère, appliquée à $\max(y,4,a,b)$, donne tout l’intervalle $[Y,Y^{3/2}]$. La relation **Ix_win** en assure la non-vacuité en chaque point. Enfin $\sqrt Y\geq2$ fournit le premier intervalle annoncé. On peut notamment prendre des intervalles successifs disjoints en choisissant chaque nouveau $y$ au-delà de l’extrémité précédente.

## 4. Comment réaliser l’entrée arithmétique

**Argument sur les résultats de référence, en attente de vérification intégrale du raccord.** Le [générateur](generer_selection_alt.py) explicite ce passage pour que les arguments, les projections et les dépendances puissent être contrôlés. Les modules **TopShape**, **ShapeOf**, **TopPlug** et **HefunFunTop** sont pris dans **ThirdPlaceSeries**.

1. **Fixer la classe avant d’oublier les témoins.** Dans **TopShape**, lignes 33–55, on conserve le début de la construction jusque **hE**. Écrivons $\mathcal A$ pour la classe de départ, $G=GChi(\psi)$, $\lambda=3/2$ et $\mathcal E=G.\mathrm{cls}(\lambda)$. La classe construite est **WithTw (WithSm (WithChN (𝒜 ∧ ℰ)))** avec conjonction point par point. La classe des estimations est **D3 3 𝒜**. L’appel **designExists_of_tuSize_aux4n_litThin** fournit **hE**. La projection **hsub** oublie le caractère, puis on joint **ChosenE**, **TuSize** et **DGamSize** pour passer à la classe des estimations. L’autre projection **hc.1.1.1.2** redonne $\mathcal E$ sur la famille initiale.

2. **Division, rangs et marge.** On conserve le pont de division **hDIV** de **TopShape**, lignes 36–47. Les dernières lignes de cette preuve fournissent **nRest**, les contrôles d’eta, d’irréductibilité et du petit rang, la première composante de **link_gl** et le contrôle spectral. Dans **HefunFunTop**, lignes 89–116, **closed_funSharp_alt** utilise les mêmes données de sélection et les mêmes lignes **rRows**. Son exposant dépend de $\varepsilon$ et des constantes extérieures. **divinN_of_hypV** apporte l’implication auxiliaire grâce à la condition du caractère, **LinkN** et le petit rang. La borne fonctionnelle forte reste utilisée.

3. **Comptage et masses sur cette classe précise.** Reprendre l’instance **HermRepUnram** de **LinkGl**, lignes 24–28. Former le paquet $p$ par **Wire.famGLmin_of_realPlaceSecondLayer** sur **D3 3 𝒜** avec **tie**, **hU** et **hG**. Dans **TuSizeOfRealPlaceSecondLayer**, lignes 14–20, les champs **p.h2b** et **p.h2v** donnent les rapports et l’égalité initiale de masse. **p.h3** apporte les estimations de degré. Sa numérotation est interne au paquet. Appliquer à la conjonction des trois champs, dans l’ordre, **division_level_prime_family**, **family_part_five_of_explicit_constants** et **countF_fam**. On obtient la condition stable de comptage. Garder aussi la conjonction des deux premiers champs comme $\mathcal X$ dans **retain**. Cela évite de redemander les deux entrées de degré exact de la [première voie](H3-H4-H9-selection-commune.md), tout en utilisant les bornes de degré de la voie longue.

4. **Récupérer la sélection au lieu de sa conséquence finale.** Dans **ShapeOf**, lignes 31–32, **forall_goal_of_shape_of_hyps** accepte une proposition cible arbitraire. On choisit pour cible la sélection enrichie. On applique **supplyChi** et **hypV_of_cls** comme dans **TopPlug**, lignes 12–15. Pour les entrées de cette construction, le générateur reprend la spécialisation de **SiegelEisensteinSecondTermHypotheses**, lignes 69–73, puis **EveryCharacterOfLiteratureOfVWin**, lignes 810–813, et **CharacterBoxes/MainConclusion**, lignes 7–11. Cette démarche reprend les résultats en amont et ne déduit pas la sélection d’une conclusion sur les zéros.

5. **Comparer les types de sortie.** Pour le caractère trivial, la conclusion visée est **Cyrilumi.Selection.trivialCharacter**. En dépliant **CharacterBoxes/Supply**, lignes 18, 22–23 et 42–43, **GlobalSchurBounds/FlipTwoThree**, lignes 476–477, et **TheoremThreeOfExplicitAndCompact**, ligne 89, on retrouve les formules de l’entrée de **one_windows**. Cette comparaison a été faite à la lecture des définitions. La jonction complète reste à vérifier dans un environnement commun.

## 5. Limite du contrôle

Le [journal](CONTROLE-FAMILLES-ALT.md) donne les résultats de compilation et le premier import manquant. Les trois modules locaux de cette étape ont compilé. Le fichier arithmétique produit par le générateur a passé l’analyse syntaxique. **Son typage et la réalisation inconditionnelle de la sélection demeurent ouverts dans ce travail.**

La voie directe utilise des estimations fortes déjà présentes dans la construction de référence. Elle laisse ouvertes **ClassMaps** et **PricesOn** pour le réseau de base de la première voie. Le résultat ne constitue pas une preuve indépendante de l’hypothèse de Riemann.
