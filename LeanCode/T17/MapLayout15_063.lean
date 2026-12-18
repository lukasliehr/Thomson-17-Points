import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_30442 : leaves15_30442.layouts = true := leaves15_30442.compact_sound (by decide +kernel)
theorem good_leaves15_30502 : leaves15_30502.layouts = true := leaves15_30502.compact_sound (by decide +kernel)
theorem good_leaves15_30563 : leaves15_30563.layouts = true := leaves15_30563.compact_sound (by decide +kernel)
theorem good_leaves15_30623 : leaves15_30623.layouts = true := leaves15_30623.compact_sound (by decide +kernel)
theorem good_leaves15_30684 : leaves15_30684.layouts = true := leaves15_30684.compact_sound (by decide +kernel)
theorem good_leaves15_30744 : leaves15_30744.layouts = true := leaves15_30744.compact_sound (by decide +kernel)
theorem good_leaves15_30805 : leaves15_30805.layouts = true := leaves15_30805.compact_sound (by decide +kernel)
theorem good_leaves15_30865 : leaves15_30865.layouts = true := leaves15_30865.compact_sound (by decide +kernel)
end T17.Maps.Layers
