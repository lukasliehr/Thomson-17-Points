import T17.SpeedOrbitReplay

/-! Equality at a split goes to the child selected by its orientation.
The other child acquires an explicit proof obligation that the comparison
fails. These obligations are inherited independently of future contractions. -/
noncomputable section
namespace T17.Speed.Ties
open T17.Labels Trees GroupRun Orbit

variable {Y : Config} {r : Row} {g : Group} {p : Code} {b : Box} {l : List Test}

def Facts (G : Grid) (x : Chords) (l : List Test) : Prop :=
  ∀ t ∈ l, ¬ passes G x t

def equalTest (u v : Test) :=
  u.atPair == v.atPair && u.cut == v.cut && u.high == v.high

theorem equalTest_eq {u v : Test} : equalTest u v = true ↔ u = v := by
  cases u; cases v
  simp only [equalTest, Bool.and_eq_true, beq_iff_eq, Test.mk.injEq, and_assoc]

def failed (l : List Test) (t : Test) (b : Box) :=
  mustFail t b || l.any (equalTest t)

def beats (b : Box) (l : List Test) : List Test → List Trees.Pair → Bool
  | t :: ts, q :: qs =>
    if t.atPair == q then beats b l ts qs
    else (failed l t b && mustPass t q b) || ((failed l t b || mustPass t q b) && beats b l ts qs)
  | _, _ => false

theorem beats_nil (b : Box) : ∀ ts qs, beats b [] ts qs = dominates b ts qs
  | [], _ => rfl
  | _::_, [] => rfl
  | t::ts,q::qs => by simp [beats, failed, dominates, beats_nil b ts qs]

theorem fail_bit {G : Grid} {x : Chords} {t : Test} (hc : Contains G x b)
    (hm : StrictMono (G t.atPair)) (hf : Facts G x l) (h : failed l t b = true) :
    digit G x t = 1 := by
  rcases Bool.or_eq_true_iff.mp h with hp|hp
  · exact Orbit.fail_bit hc hm hp
  obtain ⟨u,hu,he⟩ := List.any_eq_true.mp hp
  exact if_neg (hf _ ((equalTest_eq.mp he).symm ▸ hu))

theorem better (hr : r ∈ targets) (h : valid r p = true)
    (hc : Contains (Maximum.job r hr).grid (xx Y) b) (hf : Facts (Maximum.job r hr).grid (xx Y) l) :
    ∀ ts qs, matched r p ts qs = true → beats b l ts qs = true →
    score (Maximum.job r hr).grid (xx (Y ∘ perm h)) ts <
      score (Maximum.job r hr).grid (xx Y) ts
  | [], _, _, hd => by cases hd
  | _::_, [], _, hd => by cases hd
  | t::ts,q::qs,hm,hd => by
    have hm' := Bool.and_eq_true_iff.mp hm
    have he := oriented hr h (a:=t.atPair) (b:=q) hm'.1 Y
    let G := (Maximum.job r hr).grid
    let Z := Y ∘ perm h
    have h₁ : failed l t b = true → digit G (xx Y) t = 1 := fail_bit hc (grid_strict _ _) hf
    have h₂ : mustPass t q b = true → digit G (xx Z) t = 0 := pass_bit hc (grid_strict _ _) he
    have hrec := better hr h hc hf ts qs hm'.2
    rw [beats] at hd
    rw [score, score]
    split at hd
    · rename_i heq
      have hsame := he.2.trans (congrArg (xx Y) (beq_iff_eq.mp heq).symm)
      have hh : digit G (xx Z) t = digit G (xx Y) t := by
        have hpass : passes G (xx Z) t ↔ passes G (xx Y) t := by
          unfold passes
          rw [show xx Z t.atPair = xx Y t.atPair from hsame]
        unfold Orbit.digit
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
            unfold Orbit.digit
            split <;> omega
          · rw [h₂ ha]
            exact Nat.zero_le _
        exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hle) (hrec hr)

/-- Every included box for a minimum-score representative resists the test. -/
def Canonical (o : Guide) (G : Grid) (x : Chords) : Prop :=
  ∀ m ∈ o.moves, ∀ w l, Contains G x w → Facts G x l → beats w l o.probes m.targets ≠ true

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
  intro m hm b l hc hl hd
  have hh : valid r m.p = true ∧ matched r m.p o.probes m.targets = true :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp ho _ hm)
  have ht := hmin ((perm hh.1).trans σ) ((hin _).mpr (hσ.move hh.1))
  exact not_lt_of_ge ht (better hr hh.1 hc hl _ _ hh.2 hd)

theorem Canonical.toOrbit {o : Guide} {G : Grid} {x : Chords} (h : Canonical o G x) :
    Orbit.Canonical o G x := by
  intro m hm b hc ht
  exact h m hm b [] hc (by simp [Facts]) ((beats_nil ..).trans ht)

end T17.Speed.Ties

