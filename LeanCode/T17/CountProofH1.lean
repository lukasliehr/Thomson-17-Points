import T17.CountBind
import T17.BernGramH1

namespace T17.Counts.Code
open T17.Bern.H1
set_option maxHeartbeats 0
set_option maxRecDepth 55000
set_option Elab.async false

theorem matchedH1 : bindOK (expr dataH mh false false true) box T17.Bern.H1.slack scale = true := by
  decide +kernel

theorem provenH1 : sorted dataH false false true :=
  sorted_of_check chartH bh cone_ok sign matchedH1

end T17.Counts.Code

#print axioms T17.Counts.Code.provenH1
