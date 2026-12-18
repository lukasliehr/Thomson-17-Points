import T17.MapSection16_076
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_76_0 : leaf16_76_0.compact = true := by decide +kernel
theorem rootleaf16_76_0 : leaf16_76_0.inRoots := image_roots (by decide +kernel)
theorem covered16_76 : tier16_76.compact = true := coverleaf16_76_0
theorem rooted16_76 : tier16_76.inRoots := rootleaf16_76_0
end T17.Maps.Layers
