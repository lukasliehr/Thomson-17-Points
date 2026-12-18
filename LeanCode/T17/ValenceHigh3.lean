import T17.ValenceWide
import T17.BernGramHigh3

namespace T17.Valence
open Render Bern.High3
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem high3_id : Wide.agree 720 high 1 1 1 box Bern.High3.slack scale = true := by
  decide +kernel

theorem high3_checked : high.Checked 1 1 1 :=
  Wide.sound high_fits high3_id gram_valid

end T17.Valence
