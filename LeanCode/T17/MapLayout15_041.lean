import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_19811 : leaves15_19811.layouts = true := leaves15_19811.compact_sound (by decide +kernel)
theorem good_leaves15_19871 : leaves15_19871.layouts = true := leaves15_19871.compact_sound (by decide +kernel)
theorem good_leaves15_19931 : leaves15_19931.layouts = true := leaves15_19931.compact_sound (by decide +kernel)
theorem good_leaves15_19991 : leaves15_19991.layouts = true := leaves15_19991.compact_sound (by decide +kernel)
theorem good_leaves15_20052 : leaves15_20052.layouts = true := leaves15_20052.compact_sound (by decide +kernel)
theorem good_leaves15_20112 : leaves15_20112.layouts = true := leaves15_20112.compact_sound (by decide +kernel)
theorem good_leaves15_20173 : leaves15_20173.layouts = true := leaves15_20173.compact_sound (by decide +kernel)
theorem good_leaves15_20233 : leaves15_20233.layouts = true := leaves15_20233.compact_sound (by decide +kernel)
end T17.Maps.Layers
