import T17.RankStripeMask
import T17.RankStripeRow

/-! Read the diagonal and off-diagonal charge from a packed row. -/
noncomputable section
namespace T17.Rank.Fast.Stripe
open CAP CAP.PSD Finset Labels

def off (d : ℕ) (i : Label) :=
  Nat.sub (charges d) (mag (slot stride d i.val) pad)

def mark (a b : ℕ) (i : Label) :=
  strip (row a i) b (coeff b)

def fit (x : ℕ) := usable x && Nat.blt x (Nat.shiftLeft 1 (Nat.mul width 289))

theorem fit_low {x : ℕ} (h : fit x = true) : usable x = true := (Bool.and_eq_true_iff.mp h).1

set_option exponentiation.threshold 40000 in
theorem fit_high {x : ℕ} (h : fit x = true) : x < 2^(width*289) :=
  (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).2).trans_eq (Nat.one_shiftLeft _)

def elem (a b : ℕ) (i : Label) (j : ℕ) :=
  biased (row a i) (row b (vertex j))

variable {a b : ℕ}

theorem elem_lt (ha : fit a = true) (hb : fit b = true) (i : Label) {j : ℕ} (_ : j < 17) :
    elem a b i j < 2^width :=
  biased_lt (x := row a i) (y := row b (vertex j))
    (allV_sound (fit_low ha) i) (allV_sound (fit_low hb) (vertex j))

theorem mark_eq (ha : fit a = true) (hb : fit b = true) (i : Label) :
    mark a b i = packSum stride 17 (elem a b i) :=
  strip_eq (x := row a i) (fit_low hb) (fit_high hb) (allV_sound (fit_low ha) i)

theorem at_slot (ha : fit a = true) (hb : fit b = true) (i j : Label) :
    slot stride (mark a b i) j.val = elem a b i j.val :=
  have ht (k) (hk : k < 17) :=
    (elem_lt ha hb i hk).trans_le (Nat.pow_le_pow_right (by decide) narrow)
  (congrArg (fun t => slot stride t j.val) (mark_eq ha hb i)).trans
    (slot_packSum stride 17 (elem a b i) ht j.val j.isLt)

private theorem actual_aux (x y : Label → ℕ) (f : ℕ → ℕ → ℕ) (d : ℕ → ℕ → ℤ)
    (hp : ∀ i j, (f (x i) (y j):ℤ) = d (x i) (y j) + pad) (i j : Label) :
    (f (x i) (y (vertex j.val)):ℤ) = (Matrix.of fun p q => d (x p) (y q)) i j + pad := by
  rw [show vertex j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  exact hp _ _

theorem actual (ha : fit a = true) (hb : fit b = true) (i j : Label) :
    (elem a b i j.val : ℤ) = product a b i j + pad :=
  actual_aux (row a) (row b) biased dot (fun t u =>
    biased_eq (x := row a t) (y := row b u)
      (allV_sound (fit_low ha) t) (allV_sound (fit_low hb) u)) i j

theorem charges_nat (ha : fit a = true) (hb : fit b = true) (i : Label) :
    charges (mark a b i) = ∑ j : Label, mag (elem a b i j.val) pad :=
  (congrArg charges (mark_eq ha hb i)).trans (charges_eq (f := elem a b i) (fun _ hk => elem_lt ha hb i hk))

private theorem without (f : Label → ℕ) (i : Label) :
    (∑ j, f j) - f i = ∑ j, if j = i then 0 else f j :=
  have e : ∑ j, f j = ∑ j, ((if j = i then 0 else f j) + (if j = i then f i else 0)) :=
    sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]
  by rw [e, sum_add_distrib]; simp

private theorem remove_diag (f : Label → ℕ) (g : Label → ℤ) (i : Label)
    (hp : ∀ j, (f j:ℤ) = g j + pad) :
    (( (∑ j, mag (f j) pad) - mag (f i) pad : ℕ) : ℤ) =
      ∑ j, if j = i then 0 else |g j| := by
  rw [without (fun k => mag (f k) pad) i, Nat.cast_sum]
  exact sum_congr rfl fun j _ => by
    simp only [apply_ite (fun t : ℕ => (t:ℤ)), mag_cast, hp, add_sub_cancel_right, Nat.cast_zero]

theorem off_eq (ha : fit a = true) (hb : fit b = true) (i : Label) :
    (off (mark a b i) i : ℤ) = ∑ j, if j = i then 0 else |product a b i j| := by
  rw [off, charges_nat ha hb, at_slot ha hb, Nat.sub_eq]
  exact remove_diag (fun k => elem a b i k.val) (product a b i) i (actual ha hb i)

end T17.Rank.Fast.Stripe

