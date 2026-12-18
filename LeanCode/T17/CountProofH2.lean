import T17.CountBind
import T17.BernGramH2

namespace T17.Counts.Code
open T17.Bern.H2
set_option maxHeartbeats 0
set_option maxRecDepth 55000
set_option Elab.async false

theorem matchedH2 : bindOK (expr dataH mh false true true) box T17.Bern.H2.slack scale = true := by
  decide +kernel

theorem provenH2 : sorted dataH false true true :=
  sorted_of_check chartH bh cone_ok sign matchedH2

end T17.Counts.Code

#print axioms T17.Counts.Code.provenH2
