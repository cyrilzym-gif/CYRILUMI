# Noyau de division et identités de Gram sur une même sélection

CYRILUMI · 26 décembre 2026 · Cyril Szymanski, avec ChatGPT et Codex

Suite de la [note sur le passage complexe](Passage-complexe-26-decembre.md).

**Le contrôle métrique se déduit des hypothèses du passage.** Dans l’environnement local, le théorème **gram_hyp** donne les identités de Gram des deux niveaux et de l’action du groupe à toutes les places infinies. La construction arithmétique des entrées reste conditionnelle.

## Trois faits suffisent pour le calcul des formes

On fixe un objet $I$ vérifiant **I.Hyp s**. Pour chaque niveau, on utilise l’indépendance des sous-espaces de la décomposition, le fait que leur somme est tout l’espace et l’inversibilité des matrices du quotient. Les deux premières propriétés découlent de la validité, de la stabilité et de l’appartenance au bloc. La troisième vient de la forme de quotient.

Les projecteurs sur les parts commutent alors avec les applications qui respectent la décomposition. On applique le transfert aux termes de la somme pondérée. Pour le sous-groupe $P$, le facteur de transfert vaut $1/|P|$. La normalisation du repère par la racine carrée de $|P|$ donne ce même facteur pour la métrique. Pour l’action du groupe, l’invariance de la forme de quotient donne le facteur 1. Les identités à la place distinguée complètent le calcul.

Ainsi **PassageData** fournit la géométrie nécessaire à la synthèse. Cette preuve n’exige plus de fournir séparément une hypothèse globale sur les quotients. Elle ne prétend pas établir tous les champs de bonne formation possibles.

## Une seule cible pour la division et le passage

Le réseau source de chaque mot est reconstruit par image réciproque. L’identité de décalage se déduit de **M.nprimeDef** et de la compatibilité entière de la colonne. L’identification ponctuelle des poids, avec le transport des indices de ramification, donne **2 × FoOfR = L.Fo**. Le calcul de hauteur utilise la même normalisation des plongements.

Après identification du terme principal et des paramètres, supposons $1 ≤ C_0 ≤ C$ et $c_e ≤ C x^{ε}$. Alors $50 C_0 + 10 ≤ 60 C$. Le second terme d’erreur comporte déjà un facteur $x^{ε}$, d’où une majoration commune avec la constante $60 C$ et l’exposant $2ε$. Cette estimation concerne le paquet de division. Elle suppose les comparaisons numériques indiquées pour chaque mot avec le même $C$.

Le résultat **par_ligne** utilise une seule réalisation des colonnes à l’indice considéré. L’équivalence entière avec la cible RR et sa compatibilité métrique servent dans les deux constructions. Le théorème **familles** conserve la sélection initiale dans sa conclusion. Les bornes de comptage et **LinkN** figurent encore parmi ses prémisses.

## Un contrôle fini pour la coupe

Pour un réseau fixé, prenons un ensemble fini $S$ de générateurs additifs de l’anneau des entiers et un ensemble fini $V$ de générateurs du réseau sur son anneau de coefficients. Il suffit de prouver que chaque produit $av$, avec $a$ dans $S$ et $v$ dans $V$, appartient au réseau. Pour chaque $v$, les scalaires qui le renvoient dans le réseau forment un sous-module sur les entiers relatifs. Comme ce sous-module contient $S$, il contient l’anneau des entiers. La distributivité et la commutation des scalaires étendent la propriété à tout le réseau.

Dans la condition **CutUp**, une combinaison entière des générateurs appartenant au sous-espace requis est donc elle-même dans l’intersection. Le singleton constitué de cet élément, avec coefficient 1, fournit le témoin. La vérification de ces appartenances reste à effectuer sur les réseaux de référence.

## Périmètre du contrôle

Les 14 modules locaux de cette étape ont compilé sous Lean 4.33.1. Les 39 rapports d’axiomes interrogés ne signalent que les principes usuels d’extensionalité propositionnelle, de choix classique et de quotient. Ces vérifications réutilisent des preuves de la formalisation d’Alpöge et Claude, révision ab0b7522, via des extraits contrôlés. Cette publication présente le raisonnement et son périmètre. Les modules complets et leurs dépendances ne sont pas joints à cette note.

Le raccord natif à **HypsAlt** reste à compiler. Le premier essai s’arrête sur **Hyps.olean** manquant et la variante isolée sur **RecBridge.olean** manquant. Les hypothèses arithmétiques encore ouvertes comprennent les colonnes, leurs liens entiers, les entrées de division, les calibrages, les tests complexes et les autres bornes du noyau. La réalisation simultanée de H3, H4 et H9 reste à établir.
