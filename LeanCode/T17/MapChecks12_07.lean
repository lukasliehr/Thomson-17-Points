import T17.MapLayer12
noncomputable section
open CAP.Enum
namespace T17.Maps.Layers
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
theorem row12_84 : fastRow output12 12 input12[84] = true := by decide +kernel
theorem row12_85 : fastRow output12 12 input12[85] = true := by decide +kernel
theorem row12_86 : fastRow output12 12 input12[86] = true := by decide +kernel
end T17.Maps.Layers
