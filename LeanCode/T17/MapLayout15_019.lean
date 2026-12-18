import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_9180 : leaves15_9180.layouts = true := leaves15_9180.compact_sound (by decide +kernel)
theorem good_leaves15_9240 : leaves15_9240.layouts = true := leaves15_9240.compact_sound (by decide +kernel)
theorem good_leaves15_9301 : leaves15_9301.layouts = true := leaves15_9301.compact_sound (by decide +kernel)
theorem good_leaves15_9361 : leaves15_9361.layouts = true := leaves15_9361.compact_sound (by decide +kernel)
theorem good_leaves15_9422 : leaves15_9422.layouts = true := leaves15_9422.compact_sound (by decide +kernel)
theorem good_leaves15_9482 : leaves15_9482.layouts = true := leaves15_9482.compact_sound (by decide +kernel)
theorem good_leaves15_9543 : leaves15_9543.layouts = true := leaves15_9543.compact_sound (by decide +kernel)
theorem good_leaves15_9603 : leaves15_9603.layouts = true := leaves15_9603.compact_sound (by decide +kernel)
end T17.Maps.Layers
