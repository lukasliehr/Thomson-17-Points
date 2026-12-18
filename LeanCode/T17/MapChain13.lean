import T17.MapChain
import T17.MapLayer11
import T17.MapLayer12

noncomputable section
namespace T17.Maps.Layers

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem packed_start : (input11.map Row.g).map plain = output10 := by decide +kernel
theorem packed_link : output11 = input12.map Row.g := by decide +kernel
theorem through12 : Chain 12 output11 :=
  Chain.step (Chain.slots (by rw [packed_start]; exact through11)) complete11


end T17.Maps.Layers
#print axioms T17.Maps.Layers.through12
