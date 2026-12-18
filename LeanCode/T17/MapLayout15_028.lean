import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_13530 : leaves15_13530.layouts = true := leaves15_13530.compact_sound (by decide +kernel)
theorem good_leaves15_13590 : leaves15_13590.layouts = true := leaves15_13590.compact_sound (by decide +kernel)
theorem good_leaves15_13650 : leaves15_13650.layouts = true := leaves15_13650.compact_sound (by decide +kernel)
theorem good_leaves15_13710 : leaves15_13710.layouts = true := leaves15_13710.compact_sound (by decide +kernel)
theorem good_leaves15_13771 : leaves15_13771.layouts = true := leaves15_13771.compact_sound (by decide +kernel)
theorem good_leaves15_13831 : leaves15_13831.layouts = true := leaves15_13831.compact_sound (by decide +kernel)
theorem good_leaves15_13892 : leaves15_13892.layouts = true := leaves15_13892.compact_sound (by decide +kernel)
theorem good_leaves15_13952 : leaves15_13952.layouts = true := leaves15_13952.compact_sound (by decide +kernel)
end T17.Maps.Layers
