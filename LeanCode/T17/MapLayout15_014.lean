import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_6764 : leaves15_6764.layouts = true := leaves15_6764.compact_sound (by decide +kernel)
theorem good_leaves15_6824 : leaves15_6824.layouts = true := leaves15_6824.compact_sound (by decide +kernel)
theorem good_leaves15_6884 : leaves15_6884.layouts = true := leaves15_6884.compact_sound (by decide +kernel)
theorem good_leaves15_6944 : leaves15_6944.layouts = true := leaves15_6944.compact_sound (by decide +kernel)
theorem good_leaves15_7005 : leaves15_7005.layouts = true := leaves15_7005.compact_sound (by decide +kernel)
theorem good_leaves15_7065 : leaves15_7065.layouts = true := leaves15_7065.compact_sound (by decide +kernel)
theorem good_leaves15_7126 : leaves15_7126.layouts = true := leaves15_7126.compact_sound (by decide +kernel)
theorem good_leaves15_7186 : leaves15_7186.layouts = true := leaves15_7186.compact_sound (by decide +kernel)
end T17.Maps.Layers
