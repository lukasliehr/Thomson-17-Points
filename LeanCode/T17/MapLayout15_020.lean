import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_9664 : leaves15_9664.layouts = true := leaves15_9664.compact_sound (by decide +kernel)
theorem good_leaves15_9724 : leaves15_9724.layouts = true := leaves15_9724.compact_sound (by decide +kernel)
theorem good_leaves15_9784 : leaves15_9784.layouts = true := leaves15_9784.compact_sound (by decide +kernel)
theorem good_leaves15_9844 : leaves15_9844.layouts = true := leaves15_9844.compact_sound (by decide +kernel)
theorem good_leaves15_9905 : leaves15_9905.layouts = true := leaves15_9905.compact_sound (by decide +kernel)
theorem good_leaves15_9965 : leaves15_9965.layouts = true := leaves15_9965.compact_sound (by decide +kernel)
theorem good_leaves15_10026 : leaves15_10026.layouts = true := leaves15_10026.compact_sound (by decide +kernel)
theorem good_leaves15_10086 : leaves15_10086.layouts = true := leaves15_10086.compact_sound (by decide +kernel)
end T17.Maps.Layers
