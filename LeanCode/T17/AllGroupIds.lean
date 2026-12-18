import T17.SpeedTiesReplay
/-! Every index in the original active list must be supplied. -/
namespace T17
def fullIds : List ℕ := [0,2,3,4,5,6,9,10,11,13,14,15,18,20,21,23,24,25,26,27,30]

theorem accounted_groups : ∀ g ∈ Labels.groups, g.index ∈ fullIds := by
  decide +kernel

theorem no_further_groups : Speed.Ties.Outstanding fullIds :=
  fun _ _ g hg outside _ => (outside (accounted_groups g hg)).elim

end T17
#print axioms T17.no_further_groups
