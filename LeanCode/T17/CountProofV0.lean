import T17.CountBind
import T17.BernGramV0

namespace T17.Counts.Code
open T17.Bern.V0
set_option maxHeartbeats 0
set_option maxRecDepth 55000
set_option Elab.async false

theorem matchedV0 : bindOK (expr dataV mv false false false) box T17.Bern.V0.slack scale = true := by
  decide +kernel

theorem provenV0 : sorted dataV false false false :=
  sorted_of_check chartV bv cone_ok sign matchedV0

end T17.Counts.Code

#print axioms T17.Counts.Code.provenV0
