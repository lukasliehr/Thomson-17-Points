import T17.SpeedOrbitOrder

noncomputable section
namespace T17.Speed.Orbit
open T17.Labels Trees GroupRun

variable {Y : Config} {r : Row} {g : Group} {p : Code} {b : Box}

theorem fail_bit {G : Grid} {x : Chords} {t : Test} (hc : Contains G x b)
    (hm : StrictMono (G t.atPair)) (h : mustFail t b = true) : digit G x t = 1 := by
  have hn : ¬passes G x t := by
    cases hv : t.high <;> simp [mustFail, passes, hv] at h ⊢
    · exact (hm h).trans_le (hc _).1
    · exact (hc _).2.trans_lt (hm h)
  exact if_neg hn

theorem pass_bit {G : Grid} {x y : Chords} {t : Test} {q : Trees.Pair}
    (hc : Contains G x b) (hm : StrictMono (G q))
    (he : G t.atPair = G q ∧ y t.atPair = x q) (h : mustPass t q b = true) :
    digit G y t = 0 := by
  have hp : passes G y t := by
    cases hv : t.high <;> simp [mustPass, passes, hv, he.1, he.2] at h ⊢
    · exact (hc _).2.trans (hm.monotone h)
    · exact (hm.monotone h).trans (hc _).1
  exact if_pos hp

theorem better (hr : r ∈ targets) (h : valid r p = true)
    (hc : Contains (Maximum.job r hr).grid (xx Y) b) :
    ∀ ts qs, matched r p ts qs = true → dominates b ts qs = true →
    score (Maximum.job r hr).grid (xx (Y ∘ perm h)) ts <
      score (Maximum.job r hr).grid (xx Y) ts
  | [], _, _, hd => by cases hd
  | _::_, [], _, hd => by cases hd
  | t::ts,q::qs,hm,hd => by
    have hm' := Bool.and_eq_true_iff.mp hm
    have he := oriented hr h (a:=t.atPair) (b:=q) hm'.1 Y
    let G := (Maximum.job r hr).grid
    let Z := Y ∘ perm h
    have h₁ : mustFail t b = true → digit G (xx Y) t = 1 := fail_bit hc (grid_strict _ _)
    have h₂ : mustPass t q b = true → digit G (xx Z) t = 0 := pass_bit hc (grid_strict _ _) he
    have hrec := better hr h hc ts qs hm'.2
    rw [dominates] at hd
    rw [score, score]
    split at hd
    · rename_i heq
      have hsame := he.2.trans (congrArg (xx Y) (beq_iff_eq.mp heq).symm)
      have hh : digit G (xx Z) t = digit G (xx Y) t := by
        have hpass : passes G (xx Z) t ↔ passes G (xx Y) t := by
          unfold passes
          rw [show xx Z t.atPair = xx Y t.atPair from hsame]
        unfold digit
        split_ifs <;> tauto
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hh.le) (hrec hd)
    · rcases Bool.or_eq_true_iff.mp hd with hh|hh
      · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hh
        rw [h₁ hl,h₂ hr, zero_mul, zero_add, one_mul]
        exact (size G (xx Z) ts).trans_le (Nat.le_add_right _ _)
      · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hh
        have hle : digit G (xx Z) t ≤ digit G (xx Y) t := by
          rcases Bool.or_eq_true_iff.mp hl with ha|ha
          · rw [h₁ ha]
            unfold digit
            split <;> omega
          · rw [h₂ ha]
            exact Nat.zero_le _
        exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hle) (hrec hr)

/-- Every included box for a minimum-score representative resists the test. -/
def Canonical (o : Guide) (G : Grid) (x : Chords) : Prop :=
  ∀ m ∈ o.moves, ∀ w, Contains G x w → dominates w o.probes m.targets ≠ true

theorem canonical {o : Guide} (hr : r ∈ targets) (ho : Ready (source r g) o)
    (hf : Feasible r g Y) :
    ∃ Z, Feasible r g Z ∧ Canonical o (Maximum.job r hr).grid (xx Z) := by
  classical
  let P := Finset.univ.filter (fun σ : Equiv.Perm (Fin 17) => Feasible r g (Y ∘ σ))
  have hin (σ : Equiv.Perm (Fin 17)) : σ ∈ P ↔ Feasible r g (Y ∘ σ) := by simp [P]
  have hn : P.Nonempty := ⟨Equiv.refl _, (hin _).mpr hf⟩
  let f (σ : Equiv.Perm (Fin 17)) := score (Maximum.job r hr).grid (xx (Y ∘ σ)) o.probes
  obtain ⟨σ,hs,hmin⟩ := Finset.exists_min_image P f hn
  have hσ := (hin σ).mp hs
  refine ⟨Y ∘ σ,hσ,?_⟩
  intro m hm b hc hd
  have hh : valid r m.p = true ∧ matched r m.p o.probes m.targets = true :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp ho _ hm)
  have ht := hmin ((perm hh.1).trans σ) ((hin _).mpr (hσ.move hh.1))
  exact not_lt_of_ge ht (better hr hh.1 hc _ _ hh.2 hd)

end T17.Speed.Orbit

