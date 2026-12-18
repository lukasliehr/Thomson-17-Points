import T17.CountBind
import T17.BernGramV1

namespace T17.Counts.Code
open T17.Bern.V1
set_option maxHeartbeats 0
set_option maxRecDepth 55000
set_option Elab.async false

theorem matchedV1 : bindOK (expr dataV mv false false true) box T17.Bern.V1.slack scale = true := by
  decide +kernel

theorem provenV1 : sorted dataV false false true :=
  sorted_of_check chartV bv cone_ok sign matchedV1

end T17.Counts.Code

#print axioms T17.Counts.Code.provenV1
