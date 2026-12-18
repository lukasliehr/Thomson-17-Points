import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_18361 : leaves15_18361.layouts = true := leaves15_18361.compact_sound (by decide +kernel)
theorem good_leaves15_18421 : leaves15_18421.layouts = true := leaves15_18421.compact_sound (by decide +kernel)
theorem good_leaves15_18481 : leaves15_18481.layouts = true := leaves15_18481.compact_sound (by decide +kernel)
theorem good_leaves15_18541 : leaves15_18541.layouts = true := leaves15_18541.compact_sound (by decide +kernel)
theorem good_leaves15_18602 : leaves15_18602.layouts = true := leaves15_18602.compact_sound (by decide +kernel)
theorem good_leaves15_18662 : leaves15_18662.layouts = true := leaves15_18662.compact_sound (by decide +kernel)
theorem good_leaves15_18723 : leaves15_18723.layouts = true := leaves15_18723.compact_sound (by decide +kernel)
theorem good_leaves15_18783 : leaves15_18783.layouts = true := leaves15_18783.compact_sound (by decide +kernel)
end T17.Maps.Layers
