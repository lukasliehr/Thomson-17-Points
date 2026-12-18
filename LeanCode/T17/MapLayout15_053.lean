import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_25610 : leaves15_25610.layouts = true := leaves15_25610.compact_sound (by decide +kernel)
theorem good_leaves15_25670 : leaves15_25670.layouts = true := leaves15_25670.compact_sound (by decide +kernel)
theorem good_leaves15_25730 : leaves15_25730.layouts = true := leaves15_25730.compact_sound (by decide +kernel)
theorem good_leaves15_25790 : leaves15_25790.layouts = true := leaves15_25790.compact_sound (by decide +kernel)
theorem good_leaves15_25851 : leaves15_25851.layouts = true := leaves15_25851.compact_sound (by decide +kernel)
theorem good_leaves15_25911 : leaves15_25911.layouts = true := leaves15_25911.compact_sound (by decide +kernel)
theorem good_leaves15_25972 : leaves15_25972.layouts = true := leaves15_25972.compact_sound (by decide +kernel)
theorem good_leaves15_26032 : leaves15_26032.layouts = true := leaves15_26032.compact_sound (by decide +kernel)
end T17.Maps.Layers
