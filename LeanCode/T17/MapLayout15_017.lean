import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_8214 : leaves15_8214.layouts = true := leaves15_8214.compact_sound (by decide +kernel)
theorem good_leaves15_8274 : leaves15_8274.layouts = true := leaves15_8274.compact_sound (by decide +kernel)
theorem good_leaves15_8334 : leaves15_8334.layouts = true := leaves15_8334.compact_sound (by decide +kernel)
theorem good_leaves15_8394 : leaves15_8394.layouts = true := leaves15_8394.compact_sound (by decide +kernel)
theorem good_leaves15_8455 : leaves15_8455.layouts = true := leaves15_8455.compact_sound (by decide +kernel)
theorem good_leaves15_8515 : leaves15_8515.layouts = true := leaves15_8515.compact_sound (by decide +kernel)
theorem good_leaves15_8576 : leaves15_8576.layouts = true := leaves15_8576.compact_sound (by decide +kernel)
theorem good_leaves15_8636 : leaves15_8636.layouts = true := leaves15_8636.compact_sound (by decide +kernel)
end T17.Maps.Layers
