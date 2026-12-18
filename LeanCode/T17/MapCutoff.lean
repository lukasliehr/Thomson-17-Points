import T17.MapPop

/-! Reject oversized final splits by proving the exact degree counts. -/
noncomputable section
open CAP CAP.Enum T17.Labels
namespace T17.Maps.Layers

def tested (targets : Bank) (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  cycles q n i R && prefixOK R && allBelow (fun r => allBelow (fun s =>
    !legal R s r || R.replies.any (offers targets q n i R s r) ||
      !bounded q n i R s r) r) R.d

def guarded (targets : Bank) (n : Nat) (r : Row) : Bool :=
  layout r.g && allBelow (fun i => match r.rings[i]? with
    | none => false
    | some R => tested targets r.g n (vertex i) R) n

variable {b : Bank} {q : Graph} {n : ℕ} {i : Vertex} {R : Ring} {z : Row}

theorem tested_sound (hn : n < 17) (hi : i.val < n) (hq : layout q = true)
    (h : tested b q n i R = true) : choices b q n i R = true := by
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hc,hp⟩ := Bool.and_eq_true_iff.mp a
  refine Bool.and_eq_true_iff.mpr ⟨a,(allBelow_iff _ _).mpr (fun r hr => ?_)⟩
  have ht := (allBelow_iff _ _).mp c r hr
  refine (allBelow_iff _ _).mpr (fun s hs => ?_)
  have he := (allBelow_iff _ _).mp ht s hs
  by_cases leg : legal R s r = true
  · have hsr := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp leg).1
    rw [eligibility hq hn hi hc hp hsr hr] at he
    exact he
  · simp [Bool.eq_false_iff.mpr leg]

theorem guarded_ok (hn : n < 17) (h : guarded b n z = true) : network b n z = true := by
  obtain ⟨hq,ht⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hq,(allBelow_iff _ _).mpr fun i hi => ?_⟩
  have e := (allBelow_iff _ _).mp ht i hi
  split at e
  · contradiction
  · rename_i R hr
    rw [hr]
    exact tested_sound hn (by rw [vertex];simpa [Nat.mod_eq_of_lt (hi.trans hn)]) hq e

end T17.Maps.Layers

