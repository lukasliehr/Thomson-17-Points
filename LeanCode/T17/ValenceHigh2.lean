import T17.ValenceWide
import T17.BernGramHigh2

namespace T17.Valence
open Render Bern.High2
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem high2_id : Wide.agree 720 high 2 1 1 box Bern.High2.slack scale = true := by
  decide +kernel

theorem high2_checked : high.Checked 2 1 1 :=
  Wide.sound high_fits high2_id gram_valid

end T17.Valence
