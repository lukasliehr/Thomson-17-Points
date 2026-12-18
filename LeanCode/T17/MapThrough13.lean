import T17.MapChain13
import T17.MapChecked12

noncomputable section
namespace T17.Maps.Layers
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem through13 : Chain 13 output12 :=
  Chain.step (by rw [← packed_link]; exact through12) complete12

theorem packed_counts :
    output11.length = 87 ∧ output12.length = 313 ∧
    (input11.map fun r => (r.rings.map fun w => w.replies.length).sum).sum = 1439 ∧
    (input12.map fun r => (r.rings.map fun w => w.replies.length).sum).sum = 5842 :=
  by decide +kernel

end T17.Maps.Layers
#print axioms T17.Maps.Layers.through13

