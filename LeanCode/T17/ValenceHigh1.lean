import T17.ValenceCompact
import T17.BernGramHigh1

namespace T17.Valence
open Bern.High1
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false

theorem high1_id : Compact.check high 2 0 1 800 box Bern.High1.slack scale = true := by decide +kernel

theorem high1_checked : high.Checked 2 0 1 :=
  Compact.sound high high_fits high1_id gram_valid

end T17.Valence

