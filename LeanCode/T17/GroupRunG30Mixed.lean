import T17.GroupRunG30Prefix
import T17.GroupRunG30Short0
import T17.GroupRunG30Short1
import T17.GroupRunG30Context

/-! The original root and two independently regenerated descendants.
Each child must receive exactly its share of the pending boxes at the fork. -/
namespace T17.GroupRun.G30
open Trees V34Batch Grouped
noncomputable section

namespace Mixed

def plan : Forest := .fork R.part R0.Short.plan R1.Short.plan

theorem verified : Proof (source R.row R.group) plan false [initial] :=
  Piece.fork R.Prefix.complete R0.Short.verified R1.Short.verified

theorem closed : Closed plan 1 := legal_sound plan 1 (by decide +kernel)

theorem actual : observed plan = ⟨3,107489,53745,0⟩ :=
  closed.stats_eq.symm.trans (by decide +kernel)

theorem strict {Y : Config} {e : Labels.Event}
    (ha : admissible Y) (hc : Labels.capped Y)
    (he : Pilot.Upper Y R.row.additions) (hy : Labels.realizes Y R.row.additions)
    (hs : Labels.Survives Y R.row R.group e) (hu : Labels.value Y e.added < 65/100) :
    U < energy Y :=
  GroupRun.strict target ha hc he hy hs hu (no_fans Y) verified closed

end Mixed

theorem reduced : ∃ p, Closed p 1 ∧ Proof (source R.row R.group) p false [initial] :=
  ⟨Mixed.plan, Mixed.closed, Mixed.verified⟩

end
end T17.GroupRun.G30
#print axioms T17.GroupRun.G30.reduced
#print axioms T17.GroupRun.G30.Mixed.actual
#print axioms T17.GroupRun.G30.Mixed.strict
