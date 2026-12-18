import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_14979 : leaves15_14979.layouts = true := leaves15_14979.compact_sound (by decide +kernel)
theorem good_leaves15_15039 : leaves15_15039.layouts = true := leaves15_15039.compact_sound (by decide +kernel)
theorem good_leaves15_15100 : leaves15_15100.layouts = true := leaves15_15100.compact_sound (by decide +kernel)
theorem good_leaves15_15160 : leaves15_15160.layouts = true := leaves15_15160.compact_sound (by decide +kernel)
theorem good_leaves15_15221 : leaves15_15221.layouts = true := leaves15_15221.compact_sound (by decide +kernel)
theorem good_leaves15_15281 : leaves15_15281.layouts = true := leaves15_15281.compact_sound (by decide +kernel)
theorem good_leaves15_15342 : leaves15_15342.layouts = true := leaves15_15342.compact_sound (by decide +kernel)
theorem good_leaves15_15402 : leaves15_15402.layouts = true := leaves15_15402.compact_sound (by decide +kernel)
end T17.Maps.Layers
