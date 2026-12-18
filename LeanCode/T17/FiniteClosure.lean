import T17.MapWalkBy
import T17.AllGroupIds

/-! Closing rules for two finite coverage ledgers. No target can remain
in a list of length zero. Every group index occurs in the audited list. -/
namespace T17.Maps.Walk

theorem covered_all {roots : Graph → Prop} {ts ws : List Graph}
    (close : ReachesBy (fun g => g ∈ ws) ts → ReachesBy roots ts)
    (done : ws.length = 0) : ReachesBy roots ts :=
  close (fun _ hg => (List.not_mem_nil ((List.length_eq_zero_iff.mp done) ▸ hg)).elim)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.covered_all
#print axioms T17.no_further_groups
