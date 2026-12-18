import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_5314 : leaves15_5314.layouts = true := leaves15_5314.compact_sound (by decide +kernel)
theorem good_leaves15_5374 : leaves15_5374.layouts = true := leaves15_5374.compact_sound (by decide +kernel)
theorem good_leaves15_5435 : leaves15_5435.layouts = true := leaves15_5435.compact_sound (by decide +kernel)
theorem good_leaves15_5495 : leaves15_5495.layouts = true := leaves15_5495.compact_sound (by decide +kernel)
theorem good_leaves15_5556 : leaves15_5556.layouts = true := leaves15_5556.compact_sound (by decide +kernel)
theorem good_leaves15_5616 : leaves15_5616.layouts = true := leaves15_5616.compact_sound (by decide +kernel)
theorem good_leaves15_5677 : leaves15_5677.layouts = true := leaves15_5677.compact_sound (by decide +kernel)
theorem good_leaves15_5737 : leaves15_5737.layouts = true := leaves15_5737.compact_sound (by decide +kernel)
end T17.Maps.Layers
