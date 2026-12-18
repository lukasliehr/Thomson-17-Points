import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_483 : leaves15_483.layouts = true := leaves15_483.compact_sound (by decide +kernel)
theorem good_leaves15_543 : leaves15_543.layouts = true := leaves15_543.compact_sound (by decide +kernel)
theorem good_leaves15_603 : leaves15_603.layouts = true := leaves15_603.compact_sound (by decide +kernel)
theorem good_leaves15_663 : leaves15_663.layouts = true := leaves15_663.compact_sound (by decide +kernel)
theorem good_leaves15_724 : leaves15_724.layouts = true := leaves15_724.compact_sound (by decide +kernel)
theorem good_leaves15_784 : leaves15_784.layouts = true := leaves15_784.compact_sound (by decide +kernel)
theorem good_leaves15_845 : leaves15_845.layouts = true := leaves15_845.compact_sound (by decide +kernel)
theorem good_leaves15_905 : leaves15_905.layouts = true := leaves15_905.compact_sound (by decide +kernel)
end T17.Maps.Layers
