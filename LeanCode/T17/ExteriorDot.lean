import T17.ExteriorDotCache

namespace T17.Exterior.Dot
noncomputable section
open CAP Finset
open T17.Inner.K (E dif divide val_dif val_divide)

theorem high_zero (i j : I) (m d : Fin 6) (h : ¬ d.val + m.val ≤ 5) (r : Fin 81) :
    vec (Raw.ampRow i j m) d r = 2^44 :=
  have h₀ := Labels.allPairs_sound indices_ok i j
  have h₁ := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h₀ m (List.mem_finRange m))).2
  have h₂ : slot (45*81) (Raw.ampRow i j m) d.val = 2^44 * ones 45 81 :=
    Nat.eq_of_beq_eq_true (by
      simpa only [if_neg h] using List.all_eq_true.mp h₁ d (List.mem_finRange d))
  by
    rw [vec, ← slot_div, ← mul_assoc, ← slot_mod 45 _ 81 _ r.isLt,
      ← slot_eq (45*81), h₂, ones_eq 45 81 (by decide), ← packSum_const]
    exact slot_packSum 45 81 (fun _ => 2^44) (fun _ _ => by decide) r r.isLt

theorem read_ok {k : ℕ} (hk : k < 289) (d : Fin 6) :
    forward k d = packVec 81 (vec (row k) d) ∧
    backward k d = packVec 81 (fun r => vec (row k) d (80-r)) :=
  have h := (Enum.allBelow_iff _ _).mp ((Enum.allBelow_iff _ _).mp vectors_ok k hk) d d.isLt
  ⟨Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).1,
   Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp h).2⟩

def accum (k l d e : ℕ) : ℕ :=
  slot 97 (Nat.mul (forward k d) (backward l e)) 80 + 81*bias*bias

def offset (k l d e : ℕ) : ℕ :=
  let o := packVec 81 onesVec
  bias * (slot 97 (Nat.mul (forward k d) o) 80 + slot 97 (Nat.mul o (backward l e)) 80)

def scalar {P : Wsos.Params} (k l : ℕ) (d e : Fin 6) : E P :=
  divide (dif (accum k l d e) (offset k l d e)) (2^84)

def weight (i j : I) (m d : Fin 6) (r : Fin 81) : ℝ :=
  (Raw.signed (vec (Raw.ampRow i j m) d r) : ℝ) / 2^42

theorem scalar_val {P : Wsos.Params} (i j k : I) (m d e : Fin 6) (x y z : ℝ) :
    (scalar (index i j m) (index i k m) d e : E P).val x y z =
      ∑ r, weight i j m d r * weight i k m e r :=
  have hd := read_ok (index_lt i j m) d
  have he := read_ok (index_lt i k m) e
  have hp : accum (index i j m) (index i k m) d e =
      pos (vec (Raw.ampRow i j m) d) (vec (Raw.ampRow i k m) e) := by
    rw [accum, hd.1, he.2]
    rfl
  have hn : offset (index i j m) (index i k m) d e =
      neg (vec (Raw.ampRow i j m) d) (vec (Raw.ampRow i k m) e) := by
    simp only [offset, hd.1, he.2]
    rfl
  by
    rw [scalar, val_divide _ _ (by decide : 0 < 2^84), val_dif, hp, hn,
      cast_dot _ _ (valid_vec _ _) (valid_vec _ _)]
    simp only [Nat.cast_pow, Nat.cast_ofNat, sum_div, weight, div_mul_div_comm, ← pow_add]
end
end T17.Exterior.Dot

