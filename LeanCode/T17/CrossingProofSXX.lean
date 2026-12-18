import T17.CrossingCircuit
import T17.CrossingGramSXX

namespace T17.Crossing
open Kind

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem identitySXX : (Code.triple SXX).agreesR Bern.CrossSXX.box
    Bern.CrossSXX.slack Bern.CrossSXX.scale = true := by decide +kernel

theorem checkedSXX : SlackOK SXX :=
  Code.verified SXX (by decide : 0 < Bern.CrossSXX.scale)
    identitySXX Bern.CrossSXX.gram_valid
end T17.Crossing
