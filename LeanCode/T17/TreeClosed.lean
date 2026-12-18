import T17.TreePilotClosed

/-! C15 ordinary upper bands and all C16 pilot cases. -/
namespace T17.CertifiedTrees
open T17.Labels
noncomputable section

set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

theorem complete_upper : ∀ v : Bool, ∀ s ∈ patterns v,
    ∃ i : Fin 43, (patterns v)[i.val]? = some s ∧
      (v,i.val) ∈ Upper.Final.completedJobs := by decide +kernel

theorem selected_all (v : Bool) (s : ℕ) (b : Band) (hs : s ∈ patterns v) :
    Current.selected v s b :=
  (complete_upper v s hs).elim fun i ⟨hk,hc⟩ =>
    ⟨i.val,hk,Upper.Final.all_bands _ hc _⟩

end
end T17.CertifiedTrees
