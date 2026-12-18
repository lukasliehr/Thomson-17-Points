import T17.CountBind
import T17.BernGramV3

namespace T17.Counts.Code
open T17.Bern.V3
set_option maxHeartbeats 0
set_option maxRecDepth 55000
set_option Elab.async false

theorem matchedV3 : bindOK (expr dataV mv true true true) box T17.Bern.V3.slack scale = true := by
  decide +kernel

theorem provenV3 : sorted dataV true true true :=
  sorted_of_check chartV bv cone_ok sign matchedV3

end T17.Counts.Code

#print axioms T17.Counts.Code.provenV3
