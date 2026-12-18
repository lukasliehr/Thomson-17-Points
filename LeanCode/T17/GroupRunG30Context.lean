import T17.GroupRunEntry
import T17.GroupRunG30RBase

/-! Match the root of the seven-fragment group to the concrete target,
group, and forest entries, with no search for a suitable permutation. -/
namespace T17.GroupRun.G30
open Trees V34Batch Grouped Labels R
noncomputable section

theorem target : row ∈ targets := List.getElem_mem ..
theorem listed : group ∈ groups := List.getElem_mem ..
theorem aligned : group.graph = row.graph := rfl

theorem located : (group.index, Grouped.G30.tree) ∈ plans :=
  show plans[20]'(by decide) ∈ plans from List.getElem_mem ..

theorem no_fans (Y : Config) : starLaws Y row :=
  have h : Links.fans.all (fun f => f.graph != row.graph) = true := by decide +kernel
  fun f hf hg => (bne_iff_ne.mp (List.all_eq_true.mp h f hf) hg).elim

def bind (h : Proof data Grouped.G30.tree false s0) : Entry :=
  ⟨row, group, Grouped.G30.tree, target, listed, aligned, located, h⟩

theorem remove (h : Proof data Grouped.G30.tree false s0) (remaining : Pending [30]) :
    AllRuns :=
  GroupRun.close_all ((bind h).remove remaining)

end
end T17.GroupRun.G30
#print axioms T17.GroupRun.G30.remove
