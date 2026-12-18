import T17.ValenceWide
import T17.BernGramLow0

namespace T17.Valence
open Render Bern.Low0
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem low0_id : Wide.agree 720 low 2 0 0 box Bern.Low0.slack scale = true := by
  decide +kernel

theorem low0_checked : low.Checked 2 0 0 :=
  Wide.sound low_fits low0_id gram_valid

end T17.Valence
