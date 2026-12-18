import T17.CrossingCircuit
import T17.CrossingGramYYY

namespace T17.Crossing
open Kind

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem identityYYY : (Code.triple YYY).agreesR Bern.CrossYYY.box
    Bern.CrossYYY.slack Bern.CrossYYY.scale = true := by decide +kernel

theorem checkedYYY : SlackOK YYY :=
  Code.verified YYY (by decide : 0 < Bern.CrossYYY.scale)
    identityYYY Bern.CrossYYY.gram_valid
end T17.Crossing
