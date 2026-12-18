import T17.MapSection16_074
import T17.MapFinalIndex
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
theorem coverleaf16_74_0 : leaf16_74_0.compact = true := by decide +kernel
theorem rootleaf16_74_0 : leaf16_74_0.inRoots := high_row leaf16_74_0 high74 74 0 rfl (by decide +kernel) (by decide +kernel)
theorem covered16_74 : tier16_74.compact = true := coverleaf16_74_0
theorem rooted16_74 : tier16_74.inRoots := rootleaf16_74_0
end T17.Maps.Layers
