import T17.MapDecodeBank
import T17.MapBook15
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
theorem good_leaves15_4348 : leaves15_4348.layouts = true := leaves15_4348.compact_sound (by decide +kernel)
theorem good_leaves15_4408 : leaves15_4408.layouts = true := leaves15_4408.compact_sound (by decide +kernel)
theorem good_leaves15_4468 : leaves15_4468.layouts = true := leaves15_4468.compact_sound (by decide +kernel)
theorem good_leaves15_4528 : leaves15_4528.layouts = true := leaves15_4528.compact_sound (by decide +kernel)
theorem good_leaves15_4589 : leaves15_4589.layouts = true := leaves15_4589.compact_sound (by decide +kernel)
theorem good_leaves15_4649 : leaves15_4649.layouts = true := leaves15_4649.compact_sound (by decide +kernel)
theorem good_leaves15_4710 : leaves15_4710.layouts = true := leaves15_4710.compact_sound (by decide +kernel)
theorem good_leaves15_4770 : leaves15_4770.layouts = true := leaves15_4770.compact_sound (by decide +kernel)
end T17.Maps.Layers
