import T17.ExteriorVectors
import T17.ExteriorCode
import CAP.Core.PackedMul
import CAP.Enum.ListSound

/-! Exact dot products of the 81 entries of a radial factor.
The two cached orientations use 97-bit slots. Each product is below
2^90, so 81 summands do not produce a carry. -/
namespace T17.Exterior.Dot
noncomputable section
open CAP Finset
open T17.Inner.K (E dif divide val_dif val_divide)

def packVec (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i old => Nat.add old (Nat.shiftLeft (f i) (Nat.mul 97 i))) n

theorem packVec_eq (n : ℕ) (f : ℕ → ℕ) : packVec n f = packSum 97 n f := by
  induction n with
  | zero => simp [packVec]
  | succ n ih =>
    rw [packSum, sum_range_succ]
    exact congrArg₂ (· + ·) ih (Nat.shiftLeft_eq (f n) (97*n))

def dot (f g : ℕ → ℕ) :=
  slot 97 (packVec 81 f * packVec 81 (fun r => g (80-r))) 80

def Valid (f : ℕ → ℕ) := ∀ i, f i < 2^45

theorem dot_eq (f g : ℕ → ℕ) (hf : Valid f) (hg : Valid g) :
    dot f g = ∑ r : Fin 81, f r * g r := by
  have hlt (i j : ℕ) : f i * g (80 - j) < 2^90 :=
    (Nat.mul_lt_mul_of_lt_of_lt (hf i) (hg _)).trans_eq (by decide)
  rw [dot, packVec_eq, packVec_eq, slot_mul_packSum 97 81 f
    (fun i => g (80-i)) (2^90) (by decide) (by decide) (by decide) (fun i j _ _ => hlt i j)]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun r _ => by rw [show 80 - (81 - 1 - r.val) = r.val by omega]

def vec (row d r : ℕ) := slot 45 row (81*d+r)
theorem valid_vec (row d : ℕ) : Valid (vec row d) := fun _ => slot_lt 45 _ _

def bias := 2^44
def onesVec : ℕ → ℕ := fun _ => 1
theorem valid_ones : Valid onesVec := fun _ => (by decide : 1 < 2^45)

def pos (f g : ℕ → ℕ) := dot f g + 81 * bias * bias
def neg (f g : ℕ → ℕ) := bias * (dot f onesVec + dot onesVec g)

theorem cast_dot (f g : ℕ → ℕ) (hf : Valid f) (hg : Valid g) :
    (pos f g : ℝ) - neg f g =
      ∑ r : Fin 81, (Raw.signed (f r) : ℝ) * (Raw.signed (g r) : ℝ) := by
  rw [pos, neg, dot_eq f g hf hg, dot_eq f onesVec hf valid_ones, dot_eq onesVec g valid_ones hg]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, onesVec,
    mul_one, one_mul, bias, Nat.cast_pow, Raw.signed, Int.cast_sub, Int.cast_ofNat, Int.cast_pow,
    Int.cast_natCast]
  simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

def row (k : ℕ) := Raw.ampRows.getD k 0

def forward (k d : ℕ) := slot (97*81) (vectors.getD k (0,0)).1 d
def backward (k d : ℕ) := slot (97*81) (vectors.getD k (0,0)).2 d

def vectorCheck (k d : ℕ) : Bool :=
  let v := vec (row k) d
  Nat.beq (forward k d) (packVec 81 v) &&
    Nat.beq (backward k d) (packVec 81 (fun r => v (80-r)))

def index (i j : I) (m : Fin 6) := slot 10 Raw.ampIndex (6*(17*i.val+j.val) + m.val)

def indexCheck (i j : I) : Bool :=
  (List.finRange 6).all fun m =>
    Nat.blt (index i j m) 289 && (List.finRange 6).all fun d =>
      if d.val + m.val ≤ 5 then true else
        Nat.beq (slot (45*81) (Raw.ampRow i j m) d.val) (2^44 * ones 45 81)

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem vectors_ok : Enum.allBelow (fun k => Enum.allBelow (vectorCheck k) 6) 289 =
    true := by decide +kernel
theorem indices_ok : Labels.allPairs indexCheck = true := by decide +kernel

theorem index_lt (i j : I) (m : Fin 6) : index i j m < 289 :=
  let h := Labels.allPairs_sound indices_ok i j
  Nat.blt_eq.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h m (List.mem_finRange m))).1

end
end T17.Exterior.Dot

