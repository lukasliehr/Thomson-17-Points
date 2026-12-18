import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_4831 : leaves15_4831.layouts = true := leaves15_4831.compact_sound (by decide +kernel)
theorem good_leaves15_4891 : leaves15_4891.layouts = true := leaves15_4891.compact_sound (by decide +kernel)
theorem good_leaves15_4951 : leaves15_4951.layouts = true := leaves15_4951.compact_sound (by decide +kernel)
theorem good_leaves15_5011 : leaves15_5011.layouts = true := leaves15_5011.compact_sound (by decide +kernel)
theorem good_leaves15_5072 : leaves15_5072.layouts = true := leaves15_5072.compact_sound (by decide +kernel)
theorem good_leaves15_5132 : leaves15_5132.layouts = true := leaves15_5132.compact_sound (by decide +kernel)
theorem good_leaves15_5193 : leaves15_5193.layouts = true := leaves15_5193.compact_sound (by decide +kernel)
theorem good_leaves15_5253 : leaves15_5253.layouts = true := leaves15_5253.compact_sound (by decide +kernel)
end T17.Maps.Layers
