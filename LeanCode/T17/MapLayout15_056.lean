import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_27060 : leaves15_27060.layouts = true := leaves15_27060.compact_sound (by decide +kernel)
theorem good_leaves15_27120 : leaves15_27120.layouts = true := leaves15_27120.compact_sound (by decide +kernel)
theorem good_leaves15_27180 : leaves15_27180.layouts = true := leaves15_27180.compact_sound (by decide +kernel)
theorem good_leaves15_27240 : leaves15_27240.layouts = true := leaves15_27240.compact_sound (by decide +kernel)
theorem good_leaves15_27301 : leaves15_27301.layouts = true := leaves15_27301.compact_sound (by decide +kernel)
theorem good_leaves15_27361 : leaves15_27361.layouts = true := leaves15_27361.compact_sound (by decide +kernel)
theorem good_leaves15_27422 : leaves15_27422.layouts = true := leaves15_27422.compact_sound (by decide +kernel)
theorem good_leaves15_27482 : leaves15_27482.layouts = true := leaves15_27482.compact_sound (by decide +kernel)
end T17.Maps.Layers
