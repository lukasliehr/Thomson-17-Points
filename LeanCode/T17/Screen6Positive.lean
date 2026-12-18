import T17.Screen6OncePrice
import T17.SpeedShifted

/-! One word check proves the sign and size of every Gram lane. -/
noncomputable section
namespace T17.Screen6.Pos
open CAP Fast Speed Screen5 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 26000

def highMask := Nat.mul 1097364144128 (ones 40 306)
def expected := Nat.mul 17179869184 gridOnes
def good (g : ℕ) := Nat.beq (Nat.land g highMask) expected

theorem masks : ∀ p : Fin 136, let idx := slot 9 address p.val
    slot 40 highMask idx = 2^40-2^31 ∧ slot 40 expected idx = 17179869184 :=
  by decide +kernel

theorem slot_and (a b j : ℕ) :
    slot 40 (Nat.land a b) j = slot 40 a j &&& slot 40 b j := by
  rw [Nat.land_eq,slot_eq,Nat.and_div_two_pow,Nat.and_mod_two_pow,slot_eq,slot_eq]

def Range (v : ℕ) := 17179869184 ≤ v ∧ v < 19327352832

theorem bounds {g : ℕ} (h : good g = true) {i : ℕ} (hi : i < 136) :
    Range (slot 40 g (slot 9 address i)) :=
  let j := slot 9 address i
  let ⟨hm,he⟩ := masks ⟨i,hi⟩
  have hh : slot 40 g j &&& (2^40 - 2^31) = 17179869184 :=
    (congrArg (fun x => slot 40 g j &&& x) hm.symm).trans
      ((slot_and g highMask j).symm.trans
        ((congrArg (fun v => slot 40 v j) (Nat.eq_of_beq_eq_true h)).trans he))
  bounds_of_and_hi_eq 40 31 _ 17179869184 (by decide) (slot_lt _ _ _) hh

def amount (z h : ℕ) :=
  let x := Nat.land (Nat.shiftRight z (Nat.mul 64 h)) 18446744073709551615
  let tr := Nat.add z (Nat.mul (Nat.sub 9223372036854775808 x) Offset.stripe)
  let fail := Nat.add (Nat.add (Nat.shiftRight x 63) (Nat.sub h 383))
    (Nat.sub Offset.flags (Nat.land tr Offset.flags))
  Nat.add (Nat.shiftLeft fail 112) (Nat.add x 17179869184)

def pay : Pay := fun A _ _ _ _ _ _ _ h => frcN A (fun z => amount z h)

theorem amount_eq {a b c d e : ℕ} (z h : ℕ)
    (ha : Range a) (hb : Range b) (hc : Range c) (hd : Range d) (he : Range e) :
    amount z h = Offset.shifted z a b c d e 0 32 h := by
  simp only [amount,Offset.shifted,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Nat.shiftRight_eq,
    Nat.land_eq,Nat.sub_eq_zero_of_le ha.1,Nat.sub_eq_zero_of_le hb.1,
    Nat.sub_eq_zero_of_le hc.1,Nat.sub_eq_zero_of_le hd.1,Nat.sub_eq_zero_of_le he.1,
    Nat.sub_eq_zero_of_le (show a+(b+(c+(d+e))) ≤ 102005473279 from
      Nat.le_of_lt (lt_trans (Nat.add_lt_add ha.2
         (Nat.add_lt_add hb.2 (Nat.add_lt_add hc.2 (Nat.add_lt_add hd.2 he.2)))) (by decide))),
    Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.sub_zero,Nat.shiftRight_zero,
    show 24576 - 64 * (32 * 12) = 0 by decide,
    show h+1-32*12 = h-383 by omega, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end T17.Screen6.Pos
