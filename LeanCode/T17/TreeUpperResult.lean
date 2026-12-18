import T17.TreeUpperAll

/-! Bind every successful comparison to the actual marked pattern and its
closed band. The entries in completedJobs have checks on all three bands. -/
namespace T17.Upper
open T17.Labels
noncomputable section

variable {Y : Config} {m : ℝ} {s : ℕ} {p : Labels.Job}

theorem listed_bound (b : Band) (hcase : listed p (idOf b) = true)
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (hi : (patterns p.1)[p.2]? = some s) (h : hasMark Y p.1 s m)
    (hlo : b.lo ≤ m) (hhi : m ≤ b.hi) : False :=
  (Bool.or_eq_true_iff.mp hcase).elim
    (fun h₁ =>
      let ⟨t, ht, hmask⟩ := List.any_eq_true.mp h₁
      let code : (t.vertical = p.1 ∧ t.idx = p.2) ∧ t.band = idOf b :=
        by simpa only [ticketFor, Bool.and_eq_true, beq_iff_eq] using hmask
      exclude_marked ht ha hu hc he (by simpa only [code.1.1,code.1.2] using hi)
        (by simpa only [code.1.1] using h)
        (by simpa only [code.2,lower_id] using hlo)
        (by simpa only [code.2,upper_id] using hhi))
    (fun h₂ =>
      let ⟨t, ht, hmask⟩ := List.any_eq_true.mp h₂
      let code : (t.key.1 = p.1 ∧ t.key.2 = p.2) ∧ t.band = idOf b :=
        by simpa only [ticketFor, TreeCase.root, Bool.and_eq_true, beq_iff_eq] using hmask
      tree_marked (List.all_eq_true.mp additional_ok t ht) ha hu hc he
        (by simpa only [code.1.1,code.1.2] using hi)
        (by simpa only [code.1.1] using h)
        (by simpa only [code.2,lower_id] using hlo)
        (by simpa only [code.2,upper_id] using hhi))

theorem all_upper (hp : p ∈ completedJobs) (b : Band)
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (hi : (patterns p.1)[p.2]? = some s) (h : hasMark Y p.1 s m)
    (hlo : b.lo ≤ m) (hhi : m ≤ b.hi) : False :=
  listed_bound b (all_bands p hp _) ha hu hc he hi h hlo hhi

end
end T17.Upper

