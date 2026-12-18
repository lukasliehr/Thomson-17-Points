import T17.PackedFast

namespace T17.Fast
open Finset CAP
noncomputable section
set_option exponentiation.threshold 16000

theorem force {α : Type} (x : ℕ) (f : ℕ → α) : frcN x f = f x := rfl

theorem addUp_eq (n : ℕ) (f : ℕ → ℕ) : addUp n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => exact (congrArg (· + f n) ih).trans (sum_range_succ f n).symm

theorem repeat_eq {w : ℕ} (hw : 0 < w) (m a : ℕ) :
    a * ones w m = packSum w m (fun _ => a) := by
  rw [ones_eq w m hw, ← packSum_const]

theorem mask_rep (w m k x : ℕ) (hk : k < w) (hx : x < 2^(w*m)) :
    x &&& (mask k * ones w m) =
      packSum w m (fun j => slot w x j % 2^k) :=
  let hmask : mask k < 2^w := by
    rw [mask_eq]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) hk)
  let hab := packSum_and w m (slot w x) (fun _ => mask k)
    (fun i _ => slot_lt w x i) (fun _ _ => hmask)
  by simpa only [packSum_slot w m x hx, ← repeat_eq (Nat.zero_lt_of_lt hk),
    mask_eq, Nat.and_two_pow_sub_one_eq_mod] using hab

theorem dense_rep (n r : ℕ) :
    dense n r = packSum 40 17 (fun j => slot 40 (slot 680 n r) j % 2^16) :=
  mask_rep 40 17 16 (slot 680 n r) (by decide) (slot_lt 680 n r)

theorem dense_lt (n r : ℕ) : dense n r < 2^680 :=
  lt_of_le_of_lt Nat.and_le_left (slot_lt 680 n r)

theorem mod16 {x : ℕ} : x % 2^16 < 2^40 :=
  (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (by decide)

theorem dense_bound (n r j : ℕ) (hj : j < 17) : slot 40 (dense n r) j < 2^16 := by
  rw [dense_rep, slot_packSum 40 17 _ (fun _ _ => mod16) j hj]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem shift_row (x j : ℕ) (hj : j < 17) :
    slot 40 (slot 680 x j) j = slot 40 x (18*j) := by
  rw [slot_eq 680, slot_mod 40 _ 17 j hj, show 680*j = 40*(17*j) by omega,
    slot_div 40 _ (17*j) j, show 17*j+j = 18*j by omega]

theorem low_word (x j : ℕ) : slot 720 x j % 2^40 = slot 40 x (18*j) := by
  rw [slot_eq, slot_eq, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 40 ≤ 720))]
  rw [show 720*j = 40*(18*j) by omega]

theorem sparse_eq (x : ℕ) (hx : x < 2^680) :
    sparse x = packSum 720 17 (slot 40 x) :=
  let y := x * ones 680 17
  let hy : y = packSum 680 17 (fun _ => x) := repeat_eq (by decide) _ _
  let hlt : y < 2^(720*17) :=
    lt_of_lt_of_le ((hy.trans_lt (packSum_lt _ _ _ (fun _ _ => hx))))
      (Nat.pow_le_pow_right (by decide) (by decide))
  (mask_rep 720 17 40 y (by decide) hlt).trans
    (packSum_congr _ _ fun j hj =>
      (low_word y j).trans ((shift_row y j hj).symm.trans
        (by rw [hy, slot_packSum 680 17 _ (fun _ _ => hx) j hj])))


def mat (f : ℕ → ℕ → ℕ) :=
  packSum 720 17 (fun j => packSum 40 17 (fun i => f i j))

variable {f g : ℕ → ℕ → ℕ}

theorem mat_add (f g : ℕ → ℕ → ℕ) :
    mat (fun i j => f i j + g i j) = mat f + mat g := by
  simp only [mat, packSum_add]

theorem mat_mul (a : ℕ) (f : ℕ → ℕ → ℕ) :
    mat (fun i j => a * f i j) = a * mat f := by
  simp only [mat, packSum_mul]

theorem mat_congr (h : ∀ i j, i < 17 → j < 17 → f i j = g i j) :
    mat f = mat g :=
  packSum_congr _ _ (fun j hj => packSum_congr _ _ fun i hi => h i j hi hj)

theorem mat_sub (h : ∀ i j, i < 17 → j < 17 → g i j ≤ f i j) :
    mat f - mat g = mat (fun i j => f i j - g i j) :=
  Nat.sub_eq_of_eq_add
    ((mat_congr fun i j hi hj => (Nat.sub_add_cancel (h i j hi hj)).symm).trans
      (mat_add _ g))

theorem mat_outer (x y : ℕ → ℕ) :
    mat (fun i j => x i * y j) = packSum 40 17 x * packSum 720 17 y := by
  simp only [mat, packSum, sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem mat_one : mat (fun _ _ => 1) = gridOnes := by
  simpa only [one_mul, ones_eq 40 17 (by decide), ones_eq 720 17 (by decide)]
    using (mat_outer (fun _ => 1) (fun _ => 1)).trans (show _ = gridOnes by rw [gridOnes, ones_eq 40 17 (by decide), ones_eq 720 17 (by decide)]; rfl)

def entry (x y : ℕ) := x*y + 2147483648 - 32768*(x+y)

theorem uncompensated {x y : ℕ} (hx : x < 2^16) (hy : y < 2^16) :
    32768*(x+y) ≤ x*y + 2147483648 :=
  let hx' : (x : ℤ) ≤ 65536 := by omega
  let hy' : (y : ℤ) ≤ 65536 := by omega
  let hxy := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')
  let hpos : 0 ≤ (x : ℤ)*y := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let he : (32768:ℤ)*(x+y) ≤ (x:ℤ)*y + 2147483648 := by linarith only [hxy,hpos]
  by exact_mod_cast he


theorem entry_cast {x y : ℕ} (hx : x < 2^16) (hy : y < 2^16) :
    (entry x y : ℤ) = ((x:ℤ)-32768)*((y:ℤ)-32768)+1073741824 := by
  simp only [entry, Nat.cast_sub (uncompensated hx hy), Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

theorem entry_bound {x y : ℕ} (hx : x < 2^16) (hy : y < 2^16) :
    entry x y < 2^33 :=
  let h := Nat.mul_lt_mul_of_lt_of_lt hx hy
  show x*y + 2147483648 - 32768*(x+y) < 2^33 from by omega

def row (n r : ℕ) := slot 40 (dense n r)

theorem row_rep (n r : ℕ) : packSum 40 17 (row n r) = dense n r :=
  packSum_slot _ _ _ (dense_lt n r)

theorem product_eq (n r : ℕ) :
    product (dense n r) (sparse (dense n r)) =
      mat (fun i j => entry (row n r i) (row n r j)) :=
  let x := row n r
  let y := dense n r
  let z := sparse y
  let h1 : mat (fun i j => x i * x j) = y * z :=
    (mat_outer x x).trans (congrArg₂ (· * ·) (row_rep n r) (sparse_eq y (dense_lt n r)).symm)
  let h2 : mat (fun i _ => x i) = y * ones 720 17 :=
    by simpa only [mul_one, row_rep n r, ones_eq 720 17 (by decide), x, y]
      using mat_outer (row n r) (fun _ => 1)
  let h3 : mat (fun _ j => x j) = ones 40 17 * z :=
    by simpa only [one_mul, ones_eq 40 17 (by decide)] using
      (mat_outer (fun _ => 1) x).trans
        (congrArg (fun q => packSum 40 17 (fun _ => 1) * q) (sparse_eq y (dense_lt n r)).symm)
  let h4 : mat (fun _ _ => 2147483648) = 2147483648 * gridOnes :=
    by simpa only [mul_one] using
      (mat_mul 2147483648 (fun _ _ => 1)).trans (congrArg (2147483648 * ·) mat_one)
  let hs := mat_sub (f := fun i j => x i * x j + 2147483648)
    (g := fun i j => 32768 * (x i + x j))
    (fun i j hi hj => uncompensated (dense_bound n r i hi) (dense_bound n r j hj))
  by
    rw [mat_add, mat_mul, mat_add, h1, h2, h3, h4] at hs
    exact hs


theorem mat_const (a : ℕ) : mat (fun _ _ => a) = a * gridOnes := by
  simpa only [mul_one] using (mat_mul a (fun _ _ => 1)).trans (congrArg (a * ·) mat_one)

theorem mat_sum (r : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    mat (fun i j => ∑ k ∈ range r, f k i j) = ∑ k ∈ range r, mat (f k) := by
  simp only [mat, packSum_sum]

theorem slot_row (x i j : ℕ) (hi : i < 17) :
    slot 40 (slot 720 x j) i = slot 40 x (i + 18*j) := by
  rw [slot_eq 720, slot_mod 40 _ 18 i (by omega), show 720*j = 40*(18*j) by omega,
    slot_div 40 _ (18*j) i, Nat.add_comm (18*j) i]

theorem slot_mat (h : ∀ i j, i < 17 → j < 17 → f i j < 2^40)
    (i j : ℕ) (hi : i < 17) (hj : j < 17) : slot 40 (mat f) (i + 18*j) = f i j :=
  let hrow : ∀ j, j < 17 → (packSum 40 17 fun i => f i j) < 2^720 := fun j hj =>
    (packSum_lt _ _ _ fun i hi => h i j hi hj).trans_le
      (Nat.pow_le_pow_right (by decide) (by decide))
  by rw [← slot_row _ i j hi, mat, slot_packSum 720 17 _ hrow j hj,
    slot_packSum 40 17 _ (fun i hi => h i j hi hj) i hi]

def gramEntries (n start r i j : ℕ) :=
  (17179869184 - 1073741824*r) +
    ∑ k ∈ range r, entry (row n (start+k) i) (row n (start+k) j)

theorem biasedGram_eq (n start r : ℕ) :
    biasedGram n start r = mat (gramEntries n start r) := by
  exact
    let C := 17179869184 - 1073741824*r
    let h := fun k i j => entry (row n (start+k) i) (row n (start+k) j)
    let f := fun k => frcN (dense n (start+k)) (fun x => product x (sparse x))
    let he : ∀ k, f k = mat (h k) := fun k =>
      (force (dense n (start+k)) (fun x => product x (sparse x))).trans (product_eq n (start+k))
    let hs : addUp r f = mat (fun i j => ∑ k ∈ range r, h k i j) :=
      (addUp_eq r f).trans ((sum_congr rfl fun k _ => he k).trans (mat_sum r h).symm)
    (congrArg₂ (· + ·) (mat_const C).symm hs).trans
      (mat_add (fun _ _ => C) (fun i j => ∑ k ∈ range r, h k i j)).symm

theorem gramEntries_lt (n start r : ℕ) (hr : r ≤ 9)
    (i j : ℕ) (hi : i < 17) (hj : j < 17) :
    gramEntries n start r i j < 2^40 :=
  let hsum : (∑ k ∈ range r, entry (row n (start+k) i) (row n (start+k) j))
      ≤ (∑ _ ∈ range r, (2:ℕ)^33) :=
    sum_le_sum fun k _ =>
      (entry_bound (dense_bound n (start+k) i hi) (dense_bound n (start+k) j hj)).le
  by
    simp only [sum_const, card_range, smul_eq_mul] at hsum
    exact (show (17179869184 - 1073741824*r) + _ < 2^40 from by omega)


theorem row_entry (n r : ℕ) (i j : Fin 17) :
    (entry (row n r i) (row n r j) : ℤ) =
    ((row n r i : ℤ) - 32768) * ((row n r j : ℤ) - 32768) + 1073741824 :=
  entry_cast (dense_bound n r _ i.isLt) (dense_bound n r _ j.isLt)

theorem gramEntries_cast (n start r : ℕ) (hr : r ≤ 9) (i j : Fin 17) :
    (gramEntries n start r i.val j.val : ℤ) = 17179869184 +
      ∑ k : Fin r, ((row n (start+k) i:ℤ)-32768)*((row n (start+k) j:ℤ)-32768) := by
  simp only [gramEntries, Nat.cast_add, Nat.cast_sub (by omega : 1073741824*r ≤ 17179869184),
    Nat.cast_sum, Nat.cast_ofNat, Nat.cast_mul, row_entry n _ i j, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    ((row n (start+k) i:ℤ)-32768)*((row n (start+k) j:ℤ)-32768)) r]
  ring



def offset : Fin 5 → ℕ := ![0,9,12,16,19]
def rank : Fin 5 → ℕ := ![9,3,4,3,2]

theorem ranks : ∀ k, rank k ≤ 9 := by decide +kernel

def G (n : ℕ) (k : Fin 5) := biasedGram n (offset k) (rank k)

def F (n : ℕ) : Packed.Factors 5 where
  rank := rank
  row k r i := (row n (offset k + r.val) i.val : ℤ) - 32768

theorem getG (n : ℕ) (k : Fin 5) (i j : Fin 17) :
    (slot 40 (G n k) (i.val + 18*j.val) : ℤ) = 17179869184 + Packed.gram (F n) k i j := by
  rw [G, biasedGram_eq, slot_mat (gramEntries_lt _ _ _ (ranks k)) i j i.isLt j.isLt,
    gramEntries_cast _ _ _ (ranks k) i j]
  rfl

theorem slot_diag (n : ℕ) (k : Fin 5) (i : Fin 17) :
    (slot 40 (G n k) (Nat.mul 19 i.val) : ℤ) = 17179869184 + Packed.gram (F n) k i i :=
  (show Nat.mul 19 i.val = i.val+18*i.val from
    (show Nat.mul 19 i.val = 19*i.val from rfl).trans (by omega)).symm ▸ getG n k i i

theorem diag_cast (n : ℕ) (k : Fin 5) :
    (diag (G n k) : ℤ) = 17 * 17179869184 + ∑ i, Packed.gram (F n) k i i := by
  rw [diag, addUp_eq, ← Fin.sum_univ_eq_sum_range]
  simp only [Nat.cast_sum, slot_diag, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

theorem s5_eq (a b c d e : ℕ) : s5 a b c d e = a+b+(c+d)+e := rfl

theorem sum5 (f : Fin 5 → ℤ) :
    ∑ k, f k = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp [Fin.sum_univ_succ]

def traceAll (n : ℕ) := s5 (diag (G n 0)) (diag (G n 1)) (diag (G n 2))
  (diag (G n 3)) (diag (G n 4))

theorem traceAll_cast (n : ℕ) :
    (traceAll n : ℤ) = 85 * 17179869184 + Packed.traceZ (F n) := by
  rw [Packed.traceZ, sum_comm]
  simp only [traceAll, s5_eq, Nat.cast_add, diag_cast, sum5]
  ring

end
end T17.Fast
