import T17.MapReach
import T17.MapChecked13

namespace T17.Maps.Layers
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

theorem link13 : output12 = input13.map Row.g := by decide +kernel
theorem through14 : Chain 14 output13 :=
  Chain.step (by rw [← link13];exact through13) complete13

theorem reach14 : Covers 14 output13 :=
  Covers.extend (by rw [← link13];exact reach13) (by decide) checked13

theorem layer13_counts :
    output13.length = 1357 ∧ input13.length = 313 ∧
    (input13.map fun r => (r.rings.map fun w => w.replies.length).sum).sum = 24216 :=
  by decide +kernel

end T17.Maps.Layers
#print axioms T17.Maps.Layers.reach14

