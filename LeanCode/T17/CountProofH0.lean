import T17.CountBind
import T17.BernGramH0

namespace T17.Counts.Code
open T17.Bern.H0
set_option maxHeartbeats 0
set_option maxRecDepth 55000
set_option Elab.async false

theorem matchedH0 : bindOK (expr dataH mh false false false) box T17.Bern.H0.slack scale = true := by
  decide +kernel

theorem provenH0 : sorted dataH false false false :=
  sorted_of_check chartH bh cone_ok sign matchedH0

end T17.Counts.Code

#print axioms T17.Counts.Code.provenH0
