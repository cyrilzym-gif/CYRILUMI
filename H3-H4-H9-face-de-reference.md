# H3 et H9 sur la face de division de référence

**CYRILUMI · 26 décembre 2026 · Résultat local et correction du raccord aux colonnes**

Cyril Szymanski avec ChatGPT et Codex. Les références de lignes se rapportent à la [formalisation d’Alpöge et Claude, révision ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). La vérification locale emploie les définitions extraites des sources indiquées dans le [script de reproduction](reproduire_faces.py). Les [relevés de compilation](CONTROLE-FACE-REFERENCE.md) indiquent les dépendances et la portée du contrôle.

## 1. Le résultat au point

On fixe un point $D$, ses tailles $L$, des lignes de référence $R$ de type **DivisionRowsFace** et une face $F$ de type **DivisionPackageFace** correspondant à $R$, aux constantes $C,e$. Ces types sont ceux de **RecBridge**, lignes 590–631. La face contient en particulier les inégalités locales par mot et une preuve de passage entre les deux réseaux. On suppose que le paramètre logarithmique des lignes vaut $\Lambda=\mathrm{lam0}(D)$.

La [construction sur la face](CyrilumiDonneesDeFace.lean) prend pour réseau source la base de $F.\mathrm{Pk}$. Elle construit les objets **Places**, **WordData** et **Packet** de la [preuve numérique](H3-H9-paquet-numerique.md). Pour cette même base, écrire $\mu$ pour sa pente duale moyenne, $\kappa$ pour sa moyenne logarithmique et

$$
t=Z.x^{F.\mathrm{CHp}}Z.b-\kappa,
\qquad Z=(R.\mathrm{fc}(R.\mathrm{Zs})).Z.
$$

Le théorème **Face.bounds** donne simultanément

$$
\begin{aligned}
\mu_{\max}(D.\mathrm{div.RR})&\leq t+14\Lambda,\\
\mu_{\mathrm{dual}}(D.\mathrm{div.RR})&\leq \mu+1+28\Lambda,\\
\mu+1+28\Lambda&\leq \ell_u(C,e)\quad\text{pour tout mot }u.
\end{aligned}
$$

Il n’y a ici aucune hypothèse supplémentaire de présentation géométrique ou de comparaison entre deux mots. La preuve utilise le passage déjà présent dans la face. Elle ne démontre donc pas indépendamment le théorème de passage de la formalisation de référence.

## 2. Quels témoins ont été construits

| Donnée recherchée | Provenance sur la face |
| --- | --- |
| Régularité de la base | **wf0** transporté par **hZs**. |
| Moyenne logarithmique | **hRows** est une égalité hétérogène. **mean_eq** ramène les deux lignes au même type avec **hZs** avant de comparer leurs facteurs. |
| Contrôles locaux aux places finies | Le champ **inp** donne une entrée **DivInputs0R** par mot. **places** en extrait bases locales, support, Gram, mineurs bordés et majoration du terme de ramification. |
| Inégalité de division | **row** utilise la preuve de **RecNums.divIneq**, recompilée avec ses lemmes numériques. L’égalité des facteurs de base et de colonne vient de **extra.level**. Elle permet d’utiliser **hTie**, qui parle de la colonne. |
| Capacité commune | **packet** conserve **Q**, **de0**, **deQ**, **Q1** et **Qb** du seul mot distingué. Les autres mots gardent leurs propres plafonds. |
| Identification du réseau cible | **target_identifications** transporte les deux pentes par **eRR**, **hRR.lat** et **hRR.metric**. |

En effet, **extra.fun0** annule l’excès sur la base au seuil $t$. Le budget donne $1\leq Q$, $0\leq\delta$, $3\delta Q\leq1$ et $t+\mu+28\Lambda\leq Q$. Ainsi $\delta\leq1/3$ et $3\delta(\mu+t+28\Lambda)\leq1$. On peut appliquer **extra.passage** au seuil $t$ puis transporter les pentes. Voir **IndefSide**, lignes 331–343, **ConstantGeTwentyEight**, lignes 20–103 et **PairingConditionOfInverseMatrixIdentity**, lignes 218–272.

## 3. Correction du raccord des applications intégrales

La [présentation précédente](CyrilumiMemeSource.lean) demande une cible de type **IndefRows**. Or la colonne de **IndefCoreR** est de type **IndefColsR**. Ces deux types étendent **IndefData** avec des propriétés différentes. Il manquait donc une justification pour appliquer directement cette présentation aux colonnes de la preuve longue. Le théorème précédent conserve sa validité dans ses propres hypothèses.

La [version corrigée du transfert](CyrilumiCibleColonnes.lean) prend **IndefData** et la propriété **H0**. La colonne réelle donne exactement ces deux entrées par **toIndefData** et **h0**. Pour chaque élément du groupe, le théorème construit l’unique application entière satisfaisant l’équation du projecteur avec la largeur de la classe, sous les autres hypothèses géométriques de la [construction par blocs](H3-H9-transfert-par-blocs.md).

Dans [CyrilumiTransfertDeFace.lean](CyrilumiTransfertDeFace.lean), **Geometry.maps** utilise directement **F.Pk.core.cols**, **F.eRR**, **F.hRR** et l’égalité des fonctions de places **F.Pk.core.extra.level.1**. La proposition **Geometry F** demande encore la représentation, les deux plongements, les relations métriques avec l’espace ambiant et la comparaison des blocs. Le théorème **joint** donne sous ces hypothèses la borne plus fine de passage au seuil $t-\Lambda$, avec perte $1+\Lambda$. Les deux estimations de la section 1 sont indépendantes de cette étape supplémentaire.

Le groupe de la famille de lignes est abstrait. La seule égalité des ordres n’autorise pas à le remplacer par un groupe prédéfini. La construction géométrique permet donc le groupe du paquet. Pour la voie Alt, les données de **PassIn3** sont la piste directe pour les multiplicités. Leur raccord complet à **Geometry** reste à vérifier.

## 4. Pourquoi l’exposant de la face peut rester inconnu

La conclusion **Nonempty** de **ThirdPlaceSeries.PtKOfReal**, ligne 60, n’indique pas que la face retenue a été construite à l’exposant voulu $a$. La [première méthode](CyrilumiTransfertDeFace.lean), **from_faces**, fonctionne si l’on sait borner cet exposant. Le [théorème of_nonempty](CyrilumiLignesDeFace.lean) lève cette exigence.

Fixons les mêmes lignes $R$. Il suffit de disposer des deux données suivantes.

1. Un paquet primitif $P$ de type **IndefPkgR**, à l’exposant $a$, avec les identifications **hZs** et **hRows** sur $R$. C’est la condition **BaseAt**.
2. L’existence d’une face de division sur $R$, à constantes $C,e$. Son exposant interne est libre.

L’égalité hétérogène des lignes devient une égalité ordinaire après transport de l’indice. Le lemme **rows_eq** identifie ainsi la pente maximale, la pente duale et les facteurs logarithmiques. Les deux paquets peuvent différer par d’autres champs. Ils ont la même ligne de base au sens certifié par ces égalités.

La preuve de **reuse** utilise deux spécialisations du passage. Pour la pente duale, elle garde le seuil de la face et son propre budget. Pour la pente maximale, **extra.passage** accepte tout seuil qui majore la pente maximale de la base. On le spécialise donc au seuil $Z.x^a Z.b-\kappa$ fourni par **extra.fun0** de $P$. On obtient

$$
\begin{aligned}
\mu_{\max}(D.\mathrm{div.RR})&\leq Z.x^a Z.b-\kappa+14\Lambda,\\
\mu_{\mathrm{dual}}(D.\mathrm{div.RR})&\leq R.\mathrm{what}_2.\mathrm{muCC}+1+28\Lambda
\leq \ell_u(C,e)\quad(\forall u).
\end{aligned}
$$

La seconde spécialisation n’utilise pas sa conclusion sur le dual. On évite ainsi de substituer un seuil potentiellement plus grand dans un budget qui ne le couvrirait pas. Ce raisonnement précise et assouplit la condition de conservation du paquet formulée dans la [note précédente](H3-H9-paquet-numerique.md). Cette souplesse concerne les pentes. Elle ne permet pas de transporter arbitrairement les applications entières d’un paquet à un autre.

## 5. Conséquence pour les familles

**CommonRowsOn** demande une constante $C$ et un seuil uniformes. Au-delà de ce seuil, chaque point doit fournir $R$, les deux données de la section 4 et les normalisations de $\Lambda,x,b,\kappa$. Le théorème **from_common_rows** utilise aussi les six conditions **PiecesOn**. Pour $x$ suffisamment grand, la borne $28\Lambda\leq b$ donne

$$
x^a b +14\Lambda \leq x^{\max(a,0)+1}b .
$$

Le coût d’excès sur le réseau cible s’annule au seuil ainsi agrandi. Sous la marge $H\geq1+\max\{\max(a,0)+1,\mathrm{scalePower}(F.C_t)\}$, il en résulte **BaseDivision** puis **FixedDivision**. Il s’agit de la division recentrée.

Le [théorème select_faces](CyrilumiSelectionDesFaces.lean) impose ces conditions sur la même classe préparée que la masse et le comptage. Sous les hypothèses de sélection explicites, la famille reste fixée sur des fenêtres $[Y,Y^{3/2}]$ arbitrairement éloignées. Les indices y sont non vides. Chaque indice porte simultanément la masse exacte, le comptage **Count_at** et les deux estimations de la section 4 avec les mêmes lignes de référence.

## 6. Ce que la preuve longue doit encore fournir

Dans **ThirdPlaceSeries.Wire4F**, lignes 58–65, le paquet primitif est construit à l’exposant choisi. **ThirdPlaceSeries.PtKOfReal**, lignes 61–65, établit les deux identifications dont **BaseAt** a besoin. L’appel aux lignes 68–73 fournit l’existence d’un paquet de division. Dans **DIVRecBridgeSel**, lignes 106–112, il faut en projeter la face sur les lignes correspondantes. Les égalités d’échelle sont à relier à **IndefiniteRealisationChoice**, lignes 32–38 et 56–61, et à **NumericScaleExponentEqExtended**, lignes 34–41. Ces indications sont issues de la lecture des sources.

La compilation couvre les implications à partir des types de référence indiqués. Elle ne couvre pas l’instanciation uniforme de **CommonRowsOn** à partir de la sélection primitive Alt, la réalisation de **Geometry** ni l’obtention inconditionnelle des autres prémisses de **select_faces**. Elle n’établit pas l’hypothèse de Riemann.
