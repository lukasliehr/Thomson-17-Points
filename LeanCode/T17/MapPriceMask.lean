import T17.MapPriceFast

/-! Count all upper-triangular bytes above a given threshold. -/
noncomputable section
open CAP T17.Drawing T17.Labels T17.Rank Finset
namespace T17.Maps.Walk.Price
set_option exponentiation.threshold 2900

def upper8 : ℕ := 0x100000000000000000000000000000000010100000000000000000000000000000001010100000000000000000000000000000101010100000000000000000000000000010101010100000000000000000000000001010101010100000000000000000000000101010101010100000000000000000000010101010101010100000000000000000001010101010101010100000000000000000101010101010101010100000000000000010101010101010101010100000000000001010101010101010101010100000000000101010101010101010101010100000000010101010101010101010101010100000001010101010101010101010101010100000101010101010101010101010101010100
theorem upper_small : upper8 < 2^(8*289) := by decide +kernel

theorem upper_eq : ∀ i j : Vertex, slot 8 upper8 (addr i j) = if i < j then 1 else 0 :=
  by decide +kernel

def high (z : ℕ) := Nat.land (Nat.shiftRight z 7) upper8

theorem shifted (z n : ℕ) :
    (slot 8 (z >>> 7) n &&& 1) = ((slot 8 z n).testBit 7).toNat := by
  rw [Nat.and_one_is_mod,slot_eq,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^8),
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
    ← pow_add, add_comm 7, Nat.testBit_eq_decide_div_mod_eq,slot_eq]
  rw [show 2^8=2^7*2 by decide, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have hq := Nat.mod_lt (z / 2^(8*n+7)) (by decide : 0 < 2)
  rw [Nat.div_div_eq_div_mul,←pow_add]
  rcases (by omega : z / 2^(8*n+7) % 2 = 0 ∨ z / 2^(8*n+7) % 2 = 1)
    with h|h <;> rw [h] <;> rfl

theorem masked (z : ℕ) (i j : Vertex) :
    slot 8 (high z) (addr i j) =
      if i < j then ((slot 8 z (addr i j)).testBit 7).toNat else 0 :=
  have e : slot 8 (high z) (addr i j) = slot 8 (z >>> 7) (addr i j) &&&
      slot 8 upper8 (addr i j) := by
    simp only [high,slot,Nat.land_eq,Nat.shiftRight_eq,Nat.shiftRight_and_distrib,
      Nat.and_assoc]
    rw [← Nat.and_assoc (mask 8), Nat.and_comm (mask 8), Nat.and_assoc, Nat.and_self]
  by
    rw [e,upper_eq]
    split
    · exact shifted _ _
    · simp

theorem byte_hit {n c : ℕ} (hn : n < 70) (hc : c < 70) :
    ((n + (128-c)).testBit 7).toNat = if c ≤ n then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split <;> simp_all <;> omega

def offset8 (k : ℕ) := Nat.mul (Nat.sub 128 k) (ones 8 289)
def markers (z k : ℕ) := high (Nat.add z (offset8 k))

theorem markers_eq {f : Vertex → Vertex → ℕ} (h : ∀ i j, f i j < 70) {k : ℕ} (hk : k < 70) :
    markers (plane8 f) k =
      plane8 (fun i j => if i < j then (if k ≤ f i j then 1 else 0) else 0) :=
  have du : offset8 k = plane8 (fun _ _ => 128-k) := by
    rw [offset8,plane8,Nat.mul_eq,Nat.sub_eq,ones_eq _ _ (by decide),packSum_const 8 289 (128-k)]
  have hb : ∀ i j, f i j + (128-k) < 2^8 := fun i j => by have := h i j; omega
  plane8_ext (Nat.and_le_right.trans_lt upper_small) fun i j => by
    rw [markers,masked,Nat.add_eq,du,←plane8_add,plane8_slot hb,byte_hit (h i j) hk]


theorem sum_mod {ι : Type} [Fintype ι] {f g : ι → ℕ}
    (h : ∀ i, f i ≡ g i [MOD 255]) :
    (∑ i, f i) ≡ (∑ i, g i) [MOD 255] := by
  unfold Nat.ModEq
  rw [sum_nat_mod univ 255 f,sum_nat_mod univ 255 g]
  exact congrArg (· % 255) (sum_congr rfl fun i _ => h i)

theorem grid_mod (f : Vertex → Vertex → ℕ) :
    plane8 f ≡ (∑ i, ∑ j, f i j) [MOD 255] := by
  rw [plane8_eq]
  refine sum_mod (fun i => sum_mod fun j => ?_)
  have h1 : (2:ℕ)^8 ≡ 1 [MOD 255] := by decide
  rw [pow_mul]
  simpa only [one_pow,mul_one] using ((h1.pow (17*i.val+j.val)).mul_left (f i j))

def countGE (z k : ℕ) := Nat.mod (markers z k) 255

theorem countGE_eq {f : Vertex → Vertex → ℕ} (h : ∀ i j, f i j < 70) {k : ℕ} (hk : k < 70) :
    countGE (plane8 f) k = Packed.pairs (fun i j => if k ≤ f i j then 1 else (0:ℕ)) :=
  let a := fun i j => if i < j then (if k ≤ f i j then 1 else 0) else (0:ℕ)
  have e : Packed.pairs (fun _ _ => (1:ℕ)) = 136 := by decide +kernel
  have hab (i j : Vertex) : a i j ≤ if i < j then 1 else (0:ℕ) := by
    unfold a
    split_ifs <;> decide
  have le : ∑ i, ∑ j, a i j ≤ 136 :=
    le_trans (b := Packed.pairs (fun _ _ => (1:ℕ)))
      (sum_le_sum fun i _ => sum_le_sum fun j _ => hab i j) e.le
  have small : ∑ i, ∑ j, a i j < 255 := by omega
  (congrArg (· % 255) (markers_eq h hk)).trans
    (Eq.trans (grid_mod a) (Nat.mod_eq_of_lt small))

end T17.Maps.Walk.Price
#print axioms T17.Maps.Walk.Price.countGE_eq
