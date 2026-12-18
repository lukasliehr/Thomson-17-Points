import T17.CrossingCircuit
import T17.CrossingGramXXY

namespace T17.Crossing
open Kind

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem identityXXY : (Code.triple XXY).agreesR Bern.CrossXXY.box
    Bern.CrossXXY.slack Bern.CrossXXY.scale = true := by decide +kernel

theorem checkedXXY : SlackOK XXY :=
  Code.verified XXY (by decide : 0 < Bern.CrossXXY.scale)
    identityXXY Bern.CrossXXY.gram_valid
end T17.Crossing
