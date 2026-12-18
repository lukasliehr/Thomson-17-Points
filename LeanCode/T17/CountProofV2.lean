import T17.CountBind
import T17.BernGramV2

namespace T17.Counts.Code
open T17.Bern.V2
set_option maxHeartbeats 0
set_option maxRecDepth 55000
set_option Elab.async false

theorem matchedV2 : bindOK (expr dataV mv false true true) box T17.Bern.V2.slack scale = true := by
  decide +kernel

theorem provenV2 : sorted dataV false true true :=
  sorted_of_check chartV bv cone_ok sign matchedV2

end T17.Counts.Code

#print axioms T17.Counts.Code.provenV2
