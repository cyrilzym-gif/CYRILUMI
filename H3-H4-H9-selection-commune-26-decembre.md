# H3, H4 et H9 sur une sélection commune

**CYRILUMI · 26 décembre 2026 · Résultat conditionnel**

Une difficulté du [bilan précédent](POINT-RECHERCHE-2026-12-26.md) concernait les deux exposants qui interviennent dans nos estimations. Si l’on recommence la sélection quand l’exposant augmente, rien ne garantit que l’on retrouve les mêmes réseaux.

## Comment conserver les lignes choisies

Nous choisissons les lignes à l’exposant de base. Dans le pont arithmétique, une seule estimation doit ensuite être adaptée à la hauteur finale. Comme la variable est supérieure à un et le facteur multiplicatif positif, augmenter l’exposant préserve cette majoration. Les données de la division gardent leur capacité d’origine.

Notre vérification locale dans Lean établit ainsi une implication. Sous les hypothèses de préparation et de sélection, une même famille et les mêmes lignes fournissent simultanément la borne numérique DIVinN, le pont BridgeRowsF et les données Primitives. Le théorème conserve ces témoins sur des intervalles arbitrairement éloignés où les ensembles d’indices sont non vides.

## Deux précisions sur les hypothèses

Pour la borne numérique, il suffit de majorer la dimension de l’image de la transformation thêta par celle de son espace de départ. Le comptage par fibres et des familles génératrices permettent alors de conclure avec l’estimation de départ LinkN. La surjectivité de la transformation n’est plus requise à cette étape.

Pour le transfert, une réalisation géométrique attachée à la ligne de base peut servir à toutes les faces qui partagent cette ligne. Une fois les plongements fixés et les conditions sur les blocs satisfaites, l’application entière qui réalise chaque transfert est unique.

## Ce qui reste ouvert

Il faut vérifier que la construction arithmétique de la [formalisation de référence](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522) fournit uniformément les données de préparation, notamment les faces de division, les bornes initiales et la réalisation géométrique. Les trois fichiers proposés pour cette intégration n’ont pas été compilés dans l’arbre complet. Les contrôles locaux portent sur les implications décrites ici.

La réalisation inconditionnelle de H3, H4 et H9 reste à établir. Ce résultat ne démontre pas l’hypothèse de Riemann.

Cyril Szymanski, avec ChatGPT et Codex
