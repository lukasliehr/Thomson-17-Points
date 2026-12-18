import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_6281 : leaves15_6281.layouts = true := leaves15_6281.compact_sound (by decide +kernel)
theorem good_leaves15_6341 : leaves15_6341.layouts = true := leaves15_6341.compact_sound (by decide +kernel)
theorem good_leaves15_6401 : leaves15_6401.layouts = true := leaves15_6401.compact_sound (by decide +kernel)
theorem good_leaves15_6461 : leaves15_6461.layouts = true := leaves15_6461.compact_sound (by decide +kernel)
theorem good_leaves15_6522 : leaves15_6522.layouts = true := leaves15_6522.compact_sound (by decide +kernel)
theorem good_leaves15_6582 : leaves15_6582.layouts = true := leaves15_6582.compact_sound (by decide +kernel)
theorem good_leaves15_6643 : leaves15_6643.layouts = true := leaves15_6643.compact_sound (by decide +kernel)
theorem good_leaves15_6703 : leaves15_6703.layouts = true := leaves15_6703.compact_sound (by decide +kernel)
end T17.Maps.Layers
