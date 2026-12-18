import T17.ValenceWide
import T17.BernGramLow3

namespace T17.Valence
open Render Bern.Low3
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem low3_id : Wide.agree 720 low 1 1 1 box Bern.Low3.slack scale = true := by
  decide +kernel

theorem low3_checked : low.Checked 1 1 1 :=
  Wide.sound low_fits low3_id gram_valid

end T17.Valence
