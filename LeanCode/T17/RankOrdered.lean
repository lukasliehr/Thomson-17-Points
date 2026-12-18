import T17.RankBlock

/-! Linear-time coverage of each graph block.
A proposed bit directs the next key to one of two ordered streams.
Exact equality with the source block rules out a missing graph. -/
noncomputable section
namespace T17.Rank.Fast
open Screen5

def weave : ℕ → ℕ → List ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ → List ℕ)
    (fun _ _ _ => [])
    (fun _ f m xs ys => if Nat.beq (Nat.land m 1) 0 then
      match xs with
      | [] => []
      | a :: tail => a :: f (Nat.shiftRight m 1) tail ys
      else
      match ys with
      | [] => []
      | a :: tail => a :: f (Nat.shiftRight m 1) xs tail)

theorem weave_subset (n m : ℕ) (xs ys : List ℕ) :
    weave n m xs ys ⊆ xs ++ ys := by
  induction n generalizing m xs ys with
  | zero => exact List.nil_subset _
  | succ n ih =>
    change (if Nat.beq (Nat.land m 1) 0 then
      match xs with
      | [] => []
      | a :: tail => a :: weave n (Nat.shiftRight m 1) tail ys
      else
      match ys with
      | [] => []
      | a :: tail => a :: weave n (Nat.shiftRight m 1) xs tail) ⊆ _
    split
    · cases xs with
      | nil => exact List.nil_subset _
      | cons a as =>
        intro q h
        rcases List.mem_cons.mp h with rfl|h
        · simp
        · exact List.mem_cons_of_mem _ (ih _ _ _ h)
    · cases ys with
      | nil => exact List.nil_subset _
      | cons a as =>
        intro q h
        rcases List.mem_cons.mp h with rfl|h
        · simp
        · exact List.mem_append.mpr ((List.mem_append.mp (ih _ _ _ h)).imp_right
            (List.mem_cons_of_mem _))

theorem ordered {a : ℕ × ℕ} {b c d : List ℕ} (m r : ℕ)
    (he : blockKeys a = weave a.1 m b (weave a.1 r c d))
    (hc : Discards (c ++ d)) : Pass [a] b := by
  intro q h Y hy hu hh
  have hq : q ∈ blockKeys a := by simpa [keysOf] using h
  rw [he] at hq
  rcases List.mem_append.mp (weave_subset _ _ _ _ hq) with h|h
  · exact h
  · exact False.elim (lt_asymm hu
      (hc q (weave_subset _ _ _ _ h) Y hy hh.1 hh.2.1))

theorem ordered2 {a : ℕ × ℕ} {b c : List ℕ} (m : ℕ)
    (he : blockKeys a = weave a.1 m b c) (hc : Discards c) : Pass [a] b := by
  intro q h Y hy hu hh
  have hq : q ∈ blockKeys a := by simpa [keysOf] using h
  rw [he] at hq
  rcases List.mem_append.mp (weave_subset _ _ _ _ hq) with h|h
  · exact h
  · exact False.elim (lt_asymm hu (hc q h Y hy hh.1 hh.2.1))

end T17.Rank.Fast
