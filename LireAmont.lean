import Lean
import CyrilumiConservation

/- Analyse syntaxique seule. Aucun contrôle des types du fichier lu. -/
run_cmd do
  let env ← Lean.getEnv
  let _ ← Lean.Parser.testParseFile env "CyrilumiAmontAlt.lean"
  Lean.logInfo "Syntaxe acceptée pour CyrilumiAmontAlt.lean"

