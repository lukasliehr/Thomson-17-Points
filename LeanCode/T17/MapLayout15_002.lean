import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_966 : leaves15_966.layouts = true := leaves15_966.compact_sound (by decide +kernel)
theorem good_leaves15_1026 : leaves15_1026.layouts = true := leaves15_1026.compact_sound (by decide +kernel)
theorem good_leaves15_1086 : leaves15_1086.layouts = true := leaves15_1086.compact_sound (by decide +kernel)
theorem good_leaves15_1146 : leaves15_1146.layouts = true := leaves15_1146.compact_sound (by decide +kernel)
theorem good_leaves15_1207 : leaves15_1207.layouts = true := leaves15_1207.compact_sound (by decide +kernel)
theorem good_leaves15_1267 : leaves15_1267.layouts = true := leaves15_1267.compact_sound (by decide +kernel)
theorem good_leaves15_1328 : leaves15_1328.layouts = true := leaves15_1328.compact_sound (by decide +kernel)
theorem good_leaves15_1388 : leaves15_1388.layouts = true := leaves15_1388.compact_sound (by decide +kernel)
end T17.Maps.Layers
