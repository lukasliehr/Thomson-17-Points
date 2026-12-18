import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_3865 : leaves15_3865.layouts = true := leaves15_3865.compact_sound (by decide +kernel)
theorem good_leaves15_3925 : leaves15_3925.layouts = true := leaves15_3925.compact_sound (by decide +kernel)
theorem good_leaves15_3985 : leaves15_3985.layouts = true := leaves15_3985.compact_sound (by decide +kernel)
theorem good_leaves15_4045 : leaves15_4045.layouts = true := leaves15_4045.compact_sound (by decide +kernel)
theorem good_leaves15_4106 : leaves15_4106.layouts = true := leaves15_4106.compact_sound (by decide +kernel)
theorem good_leaves15_4166 : leaves15_4166.layouts = true := leaves15_4166.compact_sound (by decide +kernel)
theorem good_leaves15_4227 : leaves15_4227.layouts = true := leaves15_4227.compact_sound (by decide +kernel)
theorem good_leaves15_4287 : leaves15_4287.layouts = true := leaves15_4287.compact_sound (by decide +kernel)
end T17.Maps.Layers
