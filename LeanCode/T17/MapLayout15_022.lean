import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_10630 : leaves15_10630.layouts = true := leaves15_10630.compact_sound (by decide +kernel)
theorem good_leaves15_10690 : leaves15_10690.layouts = true := leaves15_10690.compact_sound (by decide +kernel)
theorem good_leaves15_10750 : leaves15_10750.layouts = true := leaves15_10750.compact_sound (by decide +kernel)
theorem good_leaves15_10810 : leaves15_10810.layouts = true := leaves15_10810.compact_sound (by decide +kernel)
theorem good_leaves15_10871 : leaves15_10871.layouts = true := leaves15_10871.compact_sound (by decide +kernel)
theorem good_leaves15_10931 : leaves15_10931.layouts = true := leaves15_10931.compact_sound (by decide +kernel)
theorem good_leaves15_10992 : leaves15_10992.layouts = true := leaves15_10992.compact_sound (by decide +kernel)
theorem good_leaves15_11052 : leaves15_11052.layouts = true := leaves15_11052.compact_sound (by decide +kernel)
end T17.Maps.Layers
