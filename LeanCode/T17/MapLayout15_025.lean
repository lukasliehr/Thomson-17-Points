import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_12080 : leaves15_12080.layouts = true := leaves15_12080.compact_sound (by decide +kernel)
theorem good_leaves15_12140 : leaves15_12140.layouts = true := leaves15_12140.compact_sound (by decide +kernel)
theorem good_leaves15_12200 : leaves15_12200.layouts = true := leaves15_12200.compact_sound (by decide +kernel)
theorem good_leaves15_12260 : leaves15_12260.layouts = true := leaves15_12260.compact_sound (by decide +kernel)
theorem good_leaves15_12321 : leaves15_12321.layouts = true := leaves15_12321.compact_sound (by decide +kernel)
theorem good_leaves15_12381 : leaves15_12381.layouts = true := leaves15_12381.compact_sound (by decide +kernel)
theorem good_leaves15_12442 : leaves15_12442.layouts = true := leaves15_12442.compact_sound (by decide +kernel)
theorem good_leaves15_12502 : leaves15_12502.layouts = true := leaves15_12502.compact_sound (by decide +kernel)
end T17.Maps.Layers
