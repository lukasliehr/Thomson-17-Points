import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_10147 : leaves15_10147.layouts = true := leaves15_10147.compact_sound (by decide +kernel)
theorem good_leaves15_10207 : leaves15_10207.layouts = true := leaves15_10207.compact_sound (by decide +kernel)
theorem good_leaves15_10267 : leaves15_10267.layouts = true := leaves15_10267.compact_sound (by decide +kernel)
theorem good_leaves15_10327 : leaves15_10327.layouts = true := leaves15_10327.compact_sound (by decide +kernel)
theorem good_leaves15_10388 : leaves15_10388.layouts = true := leaves15_10388.compact_sound (by decide +kernel)
theorem good_leaves15_10448 : leaves15_10448.layouts = true := leaves15_10448.compact_sound (by decide +kernel)
theorem good_leaves15_10509 : leaves15_10509.layouts = true := leaves15_10509.compact_sound (by decide +kernel)
theorem good_leaves15_10569 : leaves15_10569.layouts = true := leaves15_10569.compact_sound (by decide +kernel)
end T17.Maps.Layers
