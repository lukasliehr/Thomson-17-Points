import T17.CountProofV0
import T17.CountProofV1
import T17.CountProofV2
import T17.CountProofV3

namespace T17.Counts
open Code

theorem checkedV : dataV.Checked :=
  combine provenV0 provenV1 provenV2 provenV3

end T17.Counts
#print axioms T17.Counts.checkedV
