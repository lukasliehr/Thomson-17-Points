import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_21261 : leaves15_21261.layouts = true := leaves15_21261.compact_sound (by decide +kernel)
theorem good_leaves15_21321 : leaves15_21321.layouts = true := leaves15_21321.compact_sound (by decide +kernel)
theorem good_leaves15_21381 : leaves15_21381.layouts = true := leaves15_21381.compact_sound (by decide +kernel)
theorem good_leaves15_21441 : leaves15_21441.layouts = true := leaves15_21441.compact_sound (by decide +kernel)
theorem good_leaves15_21502 : leaves15_21502.layouts = true := leaves15_21502.compact_sound (by decide +kernel)
theorem good_leaves15_21562 : leaves15_21562.layouts = true := leaves15_21562.compact_sound (by decide +kernel)
theorem good_leaves15_21623 : leaves15_21623.layouts = true := leaves15_21623.compact_sound (by decide +kernel)
theorem good_leaves15_21683 : leaves15_21683.layouts = true := leaves15_21683.compact_sound (by decide +kernel)
end T17.Maps.Layers
