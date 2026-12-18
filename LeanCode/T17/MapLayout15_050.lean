import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_24160 : leaves15_24160.layouts = true := leaves15_24160.compact_sound (by decide +kernel)
theorem good_leaves15_24220 : leaves15_24220.layouts = true := leaves15_24220.compact_sound (by decide +kernel)
theorem good_leaves15_24280 : leaves15_24280.layouts = true := leaves15_24280.compact_sound (by decide +kernel)
theorem good_leaves15_24340 : leaves15_24340.layouts = true := leaves15_24340.compact_sound (by decide +kernel)
theorem good_leaves15_24401 : leaves15_24401.layouts = true := leaves15_24401.compact_sound (by decide +kernel)
theorem good_leaves15_24461 : leaves15_24461.layouts = true := leaves15_24461.compact_sound (by decide +kernel)
theorem good_leaves15_24522 : leaves15_24522.layouts = true := leaves15_24522.compact_sound (by decide +kernel)
theorem good_leaves15_24582 : leaves15_24582.layouts = true := leaves15_24582.compact_sound (by decide +kernel)
end T17.Maps.Layers
