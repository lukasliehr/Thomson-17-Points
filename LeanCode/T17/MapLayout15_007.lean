import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_3381 : leaves15_3381.layouts = true := leaves15_3381.compact_sound (by decide +kernel)
theorem good_leaves15_3441 : leaves15_3441.layouts = true := leaves15_3441.compact_sound (by decide +kernel)
theorem good_leaves15_3502 : leaves15_3502.layouts = true := leaves15_3502.compact_sound (by decide +kernel)
theorem good_leaves15_3562 : leaves15_3562.layouts = true := leaves15_3562.compact_sound (by decide +kernel)
theorem good_leaves15_3623 : leaves15_3623.layouts = true := leaves15_3623.compact_sound (by decide +kernel)
theorem good_leaves15_3683 : leaves15_3683.layouts = true := leaves15_3683.compact_sound (by decide +kernel)
theorem good_leaves15_3744 : leaves15_3744.layouts = true := leaves15_3744.compact_sound (by decide +kernel)
theorem good_leaves15_3804 : leaves15_3804.layouts = true := leaves15_3804.compact_sound (by decide +kernel)
end T17.Maps.Layers
