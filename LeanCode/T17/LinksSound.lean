import T17.LinksChecks
import T17.LabelsSound

/-! The induced six-cycles, their opposite pairs and their spans. -/
namespace T17.Links
open T17.Labels CAP.Enum
noncomputable section

variable {r : Row} {z : Vertex} {f : Fan}

theorem fan_exists (hr : r ∈ targets) (hz : (neighbors r.additions z).length = 6) :
    ∃ f ∈ fans, f.graph = r.graph ∧ f.center = z := by
  simpa only [hz, beq_self_eq_true, if_true, List.any_eq_true, Bool.and_eq_true_iff,
    beq_iff_eq] using allV_sound ((allList_iff _ _).mp complete_checked r hr) z

theorem graph_exists (hf : f ∈ fans) : ∃ r ∈ targets, r.graph = f.graph := by
  simpa only [List.any_eq_true, beq_iff_eq] using (allList_iff _ _).mp bound_checked f hf

theorem valid_fan (hr : r ∈ targets) (hf : f ∈ fans) (hg : f.graph = r.graph) :
    fanOK r f = true := by
  simpa only [hg, beq_self_eq_true, if_true] using
    (allList_iff _ _).mp ((allList_iff _ _).mp sound_checked r hr) f hf

theorem degree_six (h : fanOK r f = true) :
    (neighbors r.additions f.center).length = 6 :=
  eq_of_beq (Bool.and_eq_true_iff.mp h).1

theorem all_neighbors (h : fanOK r f = true) (i : Vertex) :
    augmented r.additions f.center i = true ↔ ∃ k, f.atPos k = i :=
  let h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  have h2 := eq_of_beq (allV_sound h1 i)
  by simp only [h2, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]

theorem cycle_edges (h : fanOK r f = true) (i j : Fin 6) :
    (f.atPos i = f.atPos j ↔ i = j) ∧
    augmented r.additions (f.atPos i) (f.atPos j) = consecutive i j :=
  let h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).2).2).1
  let h2 := (allList_iff _ _).mp h1 i (List.mem_finRange i)
  let h3 := Bool.and_eq_true_iff.mp ((allList_iff _ _).mp h2 j (List.mem_finRange j))
  ⟨by simpa only [beq_iff_eq] using Iff.of_eq (congrArg (fun b : Bool => b = true) (eq_of_beq h3.1)), eq_of_beq h3.2⟩

/-- A concrete enumeration of the induced cycle at every vertex of degree six. -/
theorem induced_six_cycle (hr : r ∈ targets) (hz : (neighbors r.additions z).length = 6) :
    ∃ c : Fin 6 → Vertex, Function.Injective c ∧
      (∀ i, augmented r.additions z i = true ↔ ∃ k, c k = i) ∧
      ∀ i j, augmented r.additions (c i) (c j) = consecutive i j :=
  (fan_exists hr hz).elim fun f ⟨hf,hg,hz'⟩ =>
    have h := valid_fan hr hf hg
    ⟨f.atPos, fun i j => (cycle_edges h i j).1.mp, hz' ▸ all_neighbors h,
      fun i j => (cycle_edges h i j).2⟩

theorem checked_incidence (h : fanOK r f = true) (k : Fin 3) :
    incidenceOK r.additions f k = true :=
  let h1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).2).2).2
  (allList_iff _ _).mp h1 k (List.mem_finRange k)

theorem incidence_spec {s : Nat} {k : Fin 3} (h : incidenceOK s f k = true) :
    let i := f.left k
    let j := f.right k
    let a := f.inc k
    a.leftCoord.val = pairIndex f.center i ∧
    a.rightCoord.val = pairIndex f.center j ∧
    a.oppCoord.val = pairIndex i j ∧
    a.leftSpan = spokeSpan s f.center i ∧
    a.rightSpan = spokeSpan s f.center j ∧
    a.oppSpan = 2 ∧ common s i j = [f.center] ∧ augmented s i j = false ∧
    (augmented s f.center i = true ∧ (common s f.center i).isEmpty = false) ∧
    (augmented s f.center j = true ∧ (common s f.center j).isEmpty = false) := by
  simpa only [incidenceOK, Bool.and_eq_true_iff, beq_iff_eq, Bool.not_eq_true'] using h

theorem span_ids {s : Nat} {k : Fin 3} (h : incidenceOK s f k = true) :
    (f.inc k).leftSpan < 2 ∧ (f.inc k).rightSpan < 2 ∧ (f.inc k).oppSpan = 2 :=
  let h1 := (incidence_spec h).2.2.2
  have hs : ∀ z i, spokeSpan s z i < 2 :=
    fun z i => if h0 : edge s z i = true then by simp [spokeSpan,h0]
               else by simp [spokeSpan,h0]
  ⟨h1.1.symm ▸ hs _ _, h1.2.1.symm ▸ hs _ _, h1.2.2.1⟩

end
end T17.Links

