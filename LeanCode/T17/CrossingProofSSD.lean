import T17.CrossingCircuit
import T17.CrossingGramSSD

namespace T17.Crossing
open Kind

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem identitySSD : (Code.triple SSD).agreesR Bern.CrossSSD.box
    Bern.CrossSSD.slack Bern.CrossSSD.scale = true := by decide +kernel

theorem checkedSSD : SlackOK SSD :=
  Code.verified SSD (by decide : 0 < Bern.CrossSSD.scale)
    identitySSD Bern.CrossSSD.gram_valid
end T17.Crossing
