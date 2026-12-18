import T17.MapSection16_075
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_75_0 : leaf16_75_0.compact = true := by decide +kernel
theorem rootleaf16_75_0 : leaf16_75_0.inRoots := price_roots (by decide +kernel)
theorem covered16_75 : tier16_75.compact = true := coverleaf16_75_0
theorem rooted16_75 : tier16_75.inRoots := rootleaf16_75_0
end T17.Maps.Layers
