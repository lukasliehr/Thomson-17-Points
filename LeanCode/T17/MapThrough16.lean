import T17.MapThrough15
import T17.MapMixed15
import T17.MapLayouts15

namespace T17.Maps.Layers
set_option maxHeartbeats 48000000
set_option maxRecDepth 100000

theorem link15 : output14 = input15.map Row.g := by decide +kernel

theorem reach16 : Covers 16 output15 :=
  Covers.mixed (by rw [← link15];exact reach15) valid15 goodTargets15 (by decide) mixed15

theorem layer15_counts : output15.length = 30926 ∧ input15.length = 6244 ∧
    (input15.map fun r => (r.rings.map fun w => w.replies.length).sum).sum = 612079 :=
  by decide +kernel

end T17.Maps.Layers
#print axioms T17.Maps.Layers.reach16

