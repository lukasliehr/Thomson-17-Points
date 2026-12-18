import T17.CountBind
import T17.BernGramH3

namespace T17.Counts.Code
open T17.Bern.H3
set_option maxHeartbeats 0
set_option maxRecDepth 55000
set_option Elab.async false

theorem matchedH3 : bindOK (expr dataH mh true true true) box T17.Bern.H3.slack scale = true := by
  decide +kernel

theorem provenH3 : sorted dataH true true true :=
  sorted_of_check chartH bh cone_ok sign matchedH3

end T17.Counts.Code

#print axioms T17.Counts.Code.provenH3
