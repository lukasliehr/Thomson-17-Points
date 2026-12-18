import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_7731 : leaves15_7731.layouts = true := leaves15_7731.compact_sound (by decide +kernel)
theorem good_leaves15_7791 : leaves15_7791.layouts = true := leaves15_7791.compact_sound (by decide +kernel)
theorem good_leaves15_7851 : leaves15_7851.layouts = true := leaves15_7851.compact_sound (by decide +kernel)
theorem good_leaves15_7911 : leaves15_7911.layouts = true := leaves15_7911.compact_sound (by decide +kernel)
theorem good_leaves15_7972 : leaves15_7972.layouts = true := leaves15_7972.compact_sound (by decide +kernel)
theorem good_leaves15_8032 : leaves15_8032.layouts = true := leaves15_8032.compact_sound (by decide +kernel)
theorem good_leaves15_8093 : leaves15_8093.layouts = true := leaves15_8093.compact_sound (by decide +kernel)
theorem good_leaves15_8153 : leaves15_8153.layouts = true := leaves15_8153.compact_sound (by decide +kernel)
end T17.Maps.Layers
