import T17.ValenceWide
import T17.BernGramHigh0

namespace T17.Valence
open Render Bern.High0
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem high0_id : Wide.agree 792 high 2 0 0 box Bern.High0.slack scale = true := by
  decide +kernel

theorem high0_checked : high.Checked 2 0 0 :=
  Wide.sound high_fits high0_id gram_valid

end T17.Valence
