import T17.ValenceWide
import T17.BernGramLow2

namespace T17.Valence
open Render Bern.Low2
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem low2_id : Wide.agree 728 low 2 1 1 box Bern.Low2.slack scale = true := by
  decide +kernel

theorem low2_checked : low.Checked 2 1 1 :=
  Wide.sound low_fits low2_id gram_valid

end T17.Valence
