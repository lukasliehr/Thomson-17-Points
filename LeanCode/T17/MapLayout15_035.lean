import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_16912 : leaves15_16912.layouts = true := leaves15_16912.compact_sound (by decide +kernel)
theorem good_leaves15_16972 : leaves15_16972.layouts = true := leaves15_16972.compact_sound (by decide +kernel)
theorem good_leaves15_17032 : leaves15_17032.layouts = true := leaves15_17032.compact_sound (by decide +kernel)
theorem good_leaves15_17092 : leaves15_17092.layouts = true := leaves15_17092.compact_sound (by decide +kernel)
theorem good_leaves15_17153 : leaves15_17153.layouts = true := leaves15_17153.compact_sound (by decide +kernel)
theorem good_leaves15_17213 : leaves15_17213.layouts = true := leaves15_17213.compact_sound (by decide +kernel)
theorem good_leaves15_17274 : leaves15_17274.layouts = true := leaves15_17274.compact_sound (by decide +kernel)
theorem good_leaves15_17334 : leaves15_17334.layouts = true := leaves15_17334.compact_sound (by decide +kernel)
end T17.Maps.Layers
