import T17.MapFast
noncomputable section
open CAP
namespace T17.Maps.Layers

def swapWord (x d m : Nat) : Nat :=
  let z := Nat.land (Nat.xor x (Nat.shiftRight x d)) m
  Nat.xor x (Nat.xor z (Nat.shiftLeft z d))

def stretch (m : Nat) := Nat.land (Nat.mul m (ones 16 17)) (ones 17 17)

def stage (x d m : Nat) :=
  swapWord (swapWord x d (Nat.mul m (ones 17 17))) (Nat.mul 17 d)
    (Nat.mul (Nat.sub (Nat.shiftLeft 1 17) 1) (stretch m))

def switches := [1,2,4,8,16,8,4,2,1]

def route : List Nat → Nat → Nat → Nat
  | [], _, x => x
  | d::l, p, x => route l (Nat.shiftRight p 16) (stage x d (Nat.land 65535 p))

def validMask (d m : Nat) := Nat.blt (Nat.shiftLeft m d) 131072 &&
  Nat.beq (Nat.land (Nat.shiftLeft m d) m) 0

def passes : List Nat → Nat → Bool
  | [], _ => true
  | d::l, p => validMask d (Nat.land 65535 p) && passes l (Nat.shiftRight p 16)

open T17.Labels (Vertex)

variable {x d m i : ℕ}

theorem swap_forward (hi : m.testBit i = true)
    (lo : d ≤ i → m.testBit (i-d) = false) :
    (swapWord x d m).testBit i = x.testBit (i+d) := by
  change (x ^^^ ((((x ^^^ (x >>> d)) &&& m) ^^^ (((x ^^^ (x >>> d)) &&& m) <<< d)))).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftLeft,
    Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,hi,Nat.testBit_and]
  have h : (decide (i ≥ d) && ((x ^^^ (x >>> d)).testBit (i-d) && m.testBit (i-d))) = false := by
    by_cases t : d ≤ i
    · simp [lo t]
    · simp [show ¬(i ≥ d) from t]
  rw [h,add_comm i]
  cases x.testBit i <;> cases x.testBit (d+i) <;> rfl

theorem swap_back (hi : m.testBit i = false) (lt : d ≤ i)
    (lo : m.testBit (i-d) = true) :
    (swapWord x d m).testBit i = x.testBit (i-d) := by
  change (x ^^^ ((((x ^^^ (x >>> d)) &&& m) ^^^ (((x ^^^ (x >>> d)) &&& m) <<< d)))).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftLeft,
    Nat.testBit_and,hi,Bool.and_false,Nat.testBit_and,lo,Nat.testBit_xor,
    Nat.testBit_shiftRight,Nat.add_sub_of_le lt,decide_eq_true lt]
  cases x.testBit i <;> cases x.testBit (i-d) <;> rfl

theorem swap_idle (hi : m.testBit i = false)
    (lo : d ≤ i → m.testBit (i-d) = false) :
    (swapWord x d m).testBit i = x.testBit i := by
  change (x ^^^ ((((x ^^^ (x >>> d)) &&& m) ^^^ (((x ^^^ (x >>> d)) &&& m) <<< d)))).testBit i = _
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftLeft,
    Nat.testBit_and,hi,Bool.and_false,Nat.testBit_and]
  by_cases t : d ≤ i
  · simp [lo t]
  · simp [show ¬(i ≥ d) from t]

theorem general_slot_bit {i j w : ℕ} (hj : j < w) (a : ℕ) :
    (slot w a i).testBit j = a.testBit (w*i+j) := by
  change ((a >>> (w*i)) &&& ((1 <<< w)-1)).testBit j = _
  rw [Nat.one_shiftLeft,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
    decide_eq_true hj,Bool.and_true]

theorem copies {w n k j : ℕ} (hw : 0 < w) (hk : k < n) (hm : m < 2^w) (hj : j < w) :
    (m * ones w n).testBit (w*k+j) = m.testBit j := by
  rw [← general_slot_bit hj,ones_eq w n hw,← packSum_const,
    slot_packSum _ _ _ (fun _ _ => hm) _ hk]

set_option exponentiation.threshold 320 in
theorem stretch_spec (hm : m < 2^16) :
    stretch m = packSum 17 17 (fun i => (m.testBit i).toNat) := by
  let z := m * ones 16 17
  have l : z < 2^(16*17) := by
    unfold z
    rw [ones_eq 16 17 (by decide),←packSum_const]
    exact packSum_lt _ _ _ (fun _ _ => hm)
  have h (k) (hk : k < 17) : z.testBit (17*k) = m.testBit k := by
    by_cases k16 : k < 16
    · rw [show 17*k = 16*k+k by omega]
      exact copies (by decide) hk hm k16
    · have f : k = 16 := by omega
      rw [f,Nat.testBit_lt_two_pow (show z < 2^(17*16) from l),Nat.testBit_lt_two_pow hm]
  have ht : z < 2^(17*17) := by omega
  change z &&& ones 17 17 = _
  rw [ones_eq 17 17 (by decide),← packSum_slot _ _ _ ht,
    packSum_and _ _ _ _ (fun _ _ => slot_lt _ _ _) (fun _ _ => by decide)]
  apply packSum_congr
  intro j hj
  have t : (slot 17 z j).testBit 0 = m.testBit j := by
    rw [general_slot_bit (by decide),add_zero,h j hj]
  rw [← t,Nat.and_one_is_mod,Nat.testBit_zero]
  have le := Nat.mod_lt (slot 17 z j) (by decide : 0 < 2)
  rcases (show slot 17 z j % 2 = 0 ∨ slot 17 z j % 2 = 1 by omega) with e|e <;> simp [e]

theorem rows (hm : m < 2^16) (i j : Vertex) :
    ((2^17-1)*stretch m).testBit (17*i.val+j.val) = m.testBit i.val := by
  have h (i) : (2^17-1) * (m.testBit i).toNat < 2^17 := by cases m.testBit i <;> decide
  rw [← general_slot_bit j.isLt,stretch_spec hm,←packSum_mul,
    slot_packSum _ _ _ (fun i _ => h i) _ i.isLt]
  cases m.testBit i.val
  · simp
  · change ((2^17 - 1) * 1).testBit _ = true
    rw [mul_one,Nat.testBit_two_pow_sub_one,decide_eq_true j.isLt]
end T17.Maps.Layers

