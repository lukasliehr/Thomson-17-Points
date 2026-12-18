import T17.ValenceCompact
import T17.BernGramLow1

namespace T17.Valence
open Bern.Low1
set_option maxHeartbeats 0
set_option maxRecDepth 60000
set_option Elab.async false

theorem low1_id : Compact.check low 2 0 1 728 box Bern.Low1.slack scale = true := by decide +kernel

theorem low1_checked : low.Checked 2 0 1 :=
  Compact.sound low low_fits low1_id gram_valid

end T17.Valence

