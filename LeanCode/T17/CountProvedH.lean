import T17.CountProofH0
import T17.CountProofH1
import T17.CountProofH2
import T17.CountProofH3

namespace T17.Counts
open Code

theorem checkedH : dataH.Checked :=
  combine provenH0 provenH1 provenH2 provenH3

end T17.Counts
#print axioms T17.Counts.checkedH
