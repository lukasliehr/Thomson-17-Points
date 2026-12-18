import T17.MapPropagation

/-! C09. A lower-score quadrilateral constrains how many deletions can
still be needed to bring a reverse node back to the admissible degree range. -/
noncomputable section
open T17.Drawing Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A B T : Atlas} {x u y v i j : Label}

def fours (A : Atlas) := (univ.filter (fun i => A.degree i = 4)).card

structure Room (A : Atlas) (n d : ℕ) : Prop where
  max : ∀ i, 6 < A.degree i → A.degree i + 3 ≤ d
  remaining : d ≤ 11 → A.surplus ≤ n
  balance : d ≤ 10 → fours A + A.surplus ≤ 8

theorem low_room {n d : ℕ} (h : A.Envelope 0) : Room A n d := by
  refine ⟨fun i hi => ?_,fun _ => ?_,fun _ => ?_⟩
  · exact (hi.not_ge (h.1 i)).elim
  · exact h.2.2.trans (Nat.zero_le _)
  · exact (Nat.add_le_add (show fours A ≤ 8 from h.2.1) h.2.2).trans (by decide)

theorem penalty_bound (A : Atlas) (h : ∀ i, A.degree i ≤ 12) (x : Label) :
    A.penalty x ≤ 17 * 2^32 := by
  have card : (A.nbr x).card ≤ 17 := (card_le_univ _).trans_eq (by simp [Label])
  calc
    _ ≤ ∑ _k ∈ A.nbr x, (2:ℕ)^32 :=
      sum_le_sum fun j _ => Nat.pow_le_pow_right (by decide) (by have := h j; omega)
    _ = (A.nbr x).card * 2^32 := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ card

theorem degree_le (h : ∀ i, A.degree i ≤ 12) (he : A.score x y ≤ A.score i j) :
    A.degree x + A.degree y ≤ A.degree i + A.degree j := by
  have prod : A.degree i * A.degree j ≤ 12 * 12 := Nat.mul_le_mul (h i) (h j)
  simp only [Atlas.score,Nat.mul_assoc] at he
  have hi := penalty_bound A h i
  have hj := penalty_bound A h j
  omega

theorem carries (s : A.Cut x u y v) {a b c d : Label} (h : (A.split x u y v).Allowed a b c d) :
    A.Allowed a b c d := by
  refine ⟨prev_box s h.box,fun i h₁ h₂ => h.exact_two _ ?_ ?_⟩
  · exact Or.inl h₁
  · exact Or.inl h₂

theorem degrees_four (A : Atlas) :
    fours A + A.surplus =
      ∑ i, ((if A.degree i = 4 then 1 else 0) + (A.degree i - 6)) := by
  simp [fours,Atlas.surplus,sum_add_distrib]

theorem spare_add (s : A.Cut x u y v) (h : A.degree x + A.degree y ≤ 11) :
    (A.split x u y v).surplus ≤ A.surplus + 1 := by
  let z := if 6 ≤ A.degree x then x else y
  have e (i : Label) : (A.split x u y v).degree i - 6 ≤
      (A.degree i - 6) + if i=z then 1 else 0 := by
    rw [s.deg]
    have ne := (s.old.dist s.reg).2.1
    by_cases a : i=x
    · subst i
      by_cases hi : 6 ≤ A.degree x <;> simp [z,hi,ne] <;> omega
    · by_cases b : i=y
      · subst i
        by_cases hi : 6 ≤ A.degree x <;> simp [z,hi,ne.symm] <;> omega
      · simp [a,b]
  simpa [Atlas.surplus,sum_add_distrib] using (sum_le_sum (s := univ) fun i _ => e i)

def level (n : ℕ) := (if n = 4 then 1 else 0) + (n - 6)
theorem same_degree (A : Atlas) (i j : Label) (hij : i ≠ j) (f : ℕ → ℕ) :
    (∑ k, f (A.degree k)) =
      (∑ k ∈ (univ.erase i).erase j, f (A.degree k)) + f (A.degree j) + f (A.degree i) := by
  rw [sum_erase_add _ _ (show j ∈ univ.erase i by simp [hij.symm]),sum_erase_add _ _ (mem_univ i)]

theorem balanced (s : A.Cut x u y v) (h : A.degree x + A.degree y ≤ 10) :
    fours (A.split x u y v) + (A.split x u y v).surplus ≤ fours A + A.surplus := by
  have ne := (s.old.dist s.reg).2.1
  have e : (∑ k ∈ (univ.erase x).erase y, level ((A.split x u y v).degree k)) =
      ∑ k ∈ (univ.erase x).erase y, level (A.degree k) := by
    refine sum_congr rfl (fun k hk => ?_)
    simp only [s.deg,if_neg (mem_erase.mp hk).1,if_neg (mem_erase.mp (mem_erase.mp hk).2).1,
      add_zero]
  rw [degrees_four,degrees_four]
  change (∑ i,level ((A.split x u y v).degree i)) ≤ ∑ i, level (A.degree i)
  rw [same_degree _ x y ne level,same_degree A x y ne level,e,s.deg,s.deg]
  have hx : 4 ≤ A.degree x := s.reg.degree _
  have hy : 4 ≤ A.degree y := s.reg.degree _
  simp only [if_neg ne.symm,if_neg ne,if_true,add_zero,level]
  split_ifs <;> omega

theorem step_room {n p : ℕ} (s : A.Cut x u y v)
    (h : Room A n p) (cut : A.degree x + A.degree y ≤ p) :
    Room (A.split x u y v) (n+1) p := by
  have hx : 4 ≤ A.degree x := s.reg.degree x
  have hy : 4 ≤ A.degree y := s.reg.degree y
  refine ⟨fun i hi => ?_,fun hp => (spare_add s (cut.trans hp)).trans
    (Nat.add_le_add_right (h.remaining hp) 1),fun hp => (balanced s (cut.trans hp)).trans
    (h.balance hp)⟩
  have ne := (s.old.dist s.reg).2.1
  rw [s.deg] at hi ⊢
  by_cases a : i=x
  · subst i
    simp only [if_neg ne, if_true]; omega
  · by_cases b : i=y
    · subst i
      simp only [if_neg ne.symm, if_true]; omega
    · simp only [if_neg a,if_neg b,add_zero] at hi ⊢
      exact h.max i hi

/-- A terminal survivor is reached by only the reverse steps of a
minimum-score completion. The bound n counts the remaining deletions. -/
inductive Origin : Atlas → ℕ → Prop
  | base {A : Atlas} (h : A.Envelope 0) : Origin A 0
  | add {A : Atlas} {x u y v : Label} {n : ℕ} (s : A.Cut x u y v) (h : A.Least x y)
      (p : Origin A n) : Origin (A.split x u y v) (n+1)

theorem Origin.env {n} (h : Origin A n) : A.Envelope n := by
  induction h with
  | base he => exact he
  | add s _ _ ih => exact s.bounds ih

theorem Origin.room {n p} (h : Origin T n) (hn : n ≤ 6) {a b c d : Label}
    (diag : T.Allowed a b c d) (hs : T.degree a + T.degree c ≤ p) : Room T n p := by
  induction h with
  | base he => exact low_room he
  | @add A x u y v n s min old ih =>
    have hdiag := carries s diag
    exact
      have ld : ∀ i, A.degree i ≤ 12 := fun i => by have := old.env.1 i; omega
      have e : A.degree a + A.degree c ≤ p := by rw [s.deg,s.deg] at hs; omega
      step_room s (ih (by omega) hdiag e) ((degree_le ld (min _ _ _ _ hdiag)).trans e)


theorem Origin.lift {n k : ℕ} (path : T.Reverse A k) (origin : Origin A n) :
    Origin T (n+k) := by
  induction path generalizing n with
  | start => exact origin
  | @erase A x u y v k s hc _ _ ih =>
    simpa only [Nat.add_assoc,Nat.add_comm 1 k] using ih (Origin.add s hc origin)

theorem new_room {n} (origin : Origin A n) (hn : n ≤ 6) (s : A.Cut x u y v) :
    Room A n (A.degree x + A.degree y) := origin.room hn s.allow le_rfl

/-- For an incoming step, the old largest degree gives a lower bound
on the cut cost, even when the step itself reduces this degree. -/
theorem high_floor {n} (origin : Origin A n) (hn : n ≤ 6) (s : A.Cut x u y v)
    (i : Label) (hi : 6 < (A.split x u y v).degree i) :
    (A.split x u y v).degree i + 3 ≤ A.degree x + A.degree y :=
  (step_room s (new_room origin hn s) le_rfl).max i hi

end T17.Maps.Walk
