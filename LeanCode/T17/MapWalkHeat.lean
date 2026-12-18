import T17.MapWalkRoll
import CAP.Core.Force

/-! A single packed bit per vertex suffices for all endpoint penalties.
A one-multiply bit scatter followed by a mask and Mersenne remainder computes
the entire neighbour sum. The extra lane width covers arbitrary state words. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


def weight (S : State) (i : Vertex) :=
  Nat.shiftLeft 1 (Nat.mul 4 (Nat.sub (S.degAt i) 4))
def heat (S : State) :=
  sumV (fun i => Nat.shiftLeft (weight S i) (Nat.mul 114 i.val))
def stripe (x : ℕ) :=
  Nat.land (Nat.mul x (ones 113 17)) (ones 114 17)
def temperature (M H : ℕ) (i : Vertex) :=
  Nat.mod (Nat.land H (Nat.mul (2^114-1) (stripe (slot 17 M i.val)))) (2^114-1)

theorem weight_bound (S : State) (i : Vertex) : weight S i ≤ 2^108 := by
  have d : S.degAt i < 2^5 := slot_lt _ _ _
  change 1 <<< (4*(S.degAt i - 4)) ≤ _
  rw [Nat.one_shiftLeft]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem heat_pack (S : State) :
    heat S = packSum 114 17 (fun i => weight S (vertex i)) := by
  rw [heat,sumV_eq,packSum,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  change (weight S i <<< (114*i.val)) = _
  rw [Nat.shiftLeft_eq]
  simp only [vertex,Nat.mod_eq_of_lt i.isLt]

set_option exponentiation.threshold 2500 in
theorem stripe_eq {r : ℕ} (hr : r < 2^17) :
    stripe r = packSum 114 17 (fun j => (r.testBit j).toNat) := by
  let z := r * ones 113 17
  have d : r < 2^113 := by omega
  have lt : z < 2^(113*17) := by
    unfold z
    rw [ones_eq _ _ (by decide),←packSum_const]
    exact packSum_lt _ _ _ (fun _ _ => d)
  have ht : z < 2^(114*17) := by omega
  change z &&& ones 114 17 = _
  rw [ones_eq _ _ (by decide),←packSum_slot _ _ _ ht,
    packSum_and _ _ _ _ (fun _ _ => slot_lt _ _ _) (fun _ _ => by decide)]
  apply packSum_congr
  intro j hj
  have e : (slot 114 z j).testBit 0 = r.testBit j := by
    rw [Layers.general_slot_bit (by decide),add_zero,show 114*j = 113*j+j by omega]
    exact Layers.copies (by decide) hj d (by omega)
  rw [← e,Nat.and_one_is_mod,Nat.testBit_zero]
  have le := Nat.mod_lt (slot 114 z j) (by decide : 0 < 2)
  rcases (show slot 114 z j % 2 = 0 ∨ slot 114 z j % 2 = 1 by omega) with e|e <;> simp [e]

theorem collect_temp (f : ℕ → ℕ) (hf : ∀ i, f i ≤ 2^108) :
    (packSum 114 17 f) % (2^114-1) = ∑ i ∈ range 17, f i := by
  have ht : ∑ i ∈ range 17, f i < 2^114-1 :=
    lt_of_le_of_lt (sum_le_sum (fun i _ => hf i)) (by simp)
  have e (i : ℕ) : f i * 2^(114*i) % (2^114-1) = f i := by
    have hm : 2^114 ≡ 1 [MOD 2^114-1] := by decide
    have h : f i * (2^114)^i ≡ f i * 1^i [MOD 2^114-1] := (hm.pow i).mul_left _
    rw [pow_mul]
    rw [one_pow,mul_one] at h
    exact Eq.trans h (Nat.mod_eq_of_lt (lt_of_le_of_lt (hf i) (by decide)))
  rw [packSum,Finset.sum_nat_mod]
  simp only [e]
  exact Nat.mod_eq_of_lt ht

theorem weight_mask (S : State) (r : ℕ) (i : Vertex) (j : ℕ) :
    weight S i &&& ((2^114-1) * (r.testBit j).toNat) =
      if r.testBit j then weight S i else 0 := by
  cases r.testBit j
  · simp
  · change weight S i &&& ((2^114 - 1) * 1) = weight S i
    rw [mul_one,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (weight_bound S i) (by decide)

theorem temperature_eq (S : State) (i : Vertex) :
    temperature S.M (heat S) i = charge S i := by
  let r := slot 17 S.M i.val
  change ((heat S &&& ((2^114-1) * stripe r)) % (2^114-1)) = _
  have h₁ (j) (_ : j < 17) : weight S (vertex j) < 2^114 :=
    lt_of_le_of_lt (weight_bound _ _) (by decide)
  have h₂ (j) (_ : j < 17) : (2^114-1)*(r.testBit j).toNat < 2^114 := by
    cases r.testBit j <;> decide
  rw [heat_pack,stripe_eq (slot_lt 17 S.M i.val),← packSum_mul,
    packSum_and _ _ _ _ h₁ h₂]
  simp only [weight_mask]
  rw [collect_temp _ (fun j => by split;exact weight_bound _ _; exact Nat.zero_le _),
    ← Fin.sum_univ_eq_sum_range,charge,sumV_eq]
  apply sum_congr rfl
  intro j _
  have e : r.testBit j.val = adjacent S.M i j := by
    rw [adjacent_eq]
    exact Layers.slot_bit _ _ _
  simp only [e,vertex,Nat.mod_eq_of_lt j.isLt]
  rfl

def weighted (S : State) (H : ℕ) (e : Pair) :=
  Nat.add (Nat.shiftLeft (priority S e.1 e.2) 48)
    (Nat.add (temperature S.M H e.1) (temperature S.M H e.2))

theorem weighted_eq (S : State) (e : Pair) : weighted S (heat S) e = score S e := by
  rw [weighted,temperature_eq,temperature_eq];rfl

end T17.Maps.Walk
