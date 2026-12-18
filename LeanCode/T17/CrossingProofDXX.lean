import T17.CrossingCircuit
import T17.CrossingGramDXX

namespace T17.Crossing
open Kind

set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem identityDXX : (Code.triple DXX).agreesR Bern.CrossDXX.box
    Bern.CrossDXX.slack Bern.CrossDXX.scale = true := by decide +kernel

theorem checkedDXX : SlackOK DXX :=
  Code.verified DXX (by decide : 0 < Bern.CrossDXX.scale)
    identityDXX Bern.CrossDXX.gram_valid
end T17.Crossing
