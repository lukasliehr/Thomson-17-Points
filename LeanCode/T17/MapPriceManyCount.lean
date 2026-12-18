import T17.MapPriceMany

/-! One product sums the bytes in every comparison mask. A small positive
offset keeps the desired byte independent of carry from the preceding
lane, so it is unnecessary to double the lane width. -/
noncomputable section
open CAP T17.Labels T17.Drawing Finset
namespace T17.Maps.Walk.Price.Many
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000

def term (x : ℕ) := ones 8 289 * x + 2^2288

theorem carry {w m : ℕ} (hw : 2314 ≤ w) {v : ℕ → ℕ} (hv : ∀ i, v i ≤ upper8) :
    packSum w m (fun j => term (v j)) / 2^(w*m) < 2^2180 := by
  have e : term upper8 < 2^2180 * 2^2313 := by decide +kernel
  have bl : 2^2313 < (2:ℕ)^w :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  calc
    _ ≤ packSum w m (fun _ => 2^2180 * 2^2313) := by
      apply sum_le_sum
      intro i _
      exact Nat.mul_le_mul_right _ ((Nat.add_le_add_right
        (Nat.mul_le_mul_left (ones 8 289) (hv i)) (2^2288)).trans e.le)
    _ = 2^2180 * packSum w m (fun _ => 2^2313) := packSum_mul _ _ _ _
    _ < _ := Nat.mul_lt_mul_of_pos_left
      (packSum_lt w m _ (fun _ _ => bl)) (Nat.two_pow_pos _)

theorem keep_byte {w : ℕ} (hw : 2314 ≤ w) (x : ℕ) :
    ((x % 2^w) >>> 2304) &&& 255 = x / 2^2304 % 256 := by
  have h : 2^2312 ∣ (2:ℕ)^w := pow_dvd_pow _ (by omega)
  rw [Nat.shiftRight_eq_div_pow,show 255 = 2^8-1 by decide,Nat.and_two_pow_sub_one_eq_mod,
      ←Nat.mod_mul_right_div_self,←pow_add,Nat.mod_mod_of_dvd _ h,show 2312=2304+8 by decide,pow_add,
      Nat.mod_mul_right_div_self]
  rfl

theorem tagged {x b : ℕ} (hx : x ≤ upper8) (hb : b < 2^2180) :
    (b + term x) / 2^2304 % 256 = x % 255 := by
  have hm : (ones 8 289 : ℕ) = (2^2312 - 1)/255 := by decide +kernel
  have am : upper8 < 2^2180 := by decide +kernel
  have e : (b + term x) / 2^2304 = x%255 + 256*(x/255) := by
    apply Nat.div_eq_of_lt_le <;> rw [term,hm] <;> norm_num <;> omega
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : x % 255 < 256)]

theorem sum_slot {w n : ℕ} (hw : 2314 ≤ w) {v : ℕ → ℕ}
    (hv : ∀ i, v i ≤ upper8) (j : ℕ) (hj : j < n) :
    ((slot w (packSum w n (fun i => term (v i))) j) >>> 2304) &&& 255 = v j % 255 := by
  rw [slot_eq,packSum_split w j n _ hj.le,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    show n-j = (n-j-1)+1 by omega,packSum_succ,Nat.zero_add,←Nat.add_assoc,
    Nat.add_mul_mod_self_left,keep_byte hw]
  exact tagged (hv j) (carry hw hv)

def counts (w n a : ℕ) := filterSlots w n
  (Nat.add (Nat.mul (ones 8 289) a) (Nat.mul (Nat.shiftLeft 1 2288) (ones w n))) 255 2304

theorem counts_eq {w n : ℕ} (hw : 2314 ≤ w) {v : ℕ → ℕ} (hv : ∀ i, v i ≤ upper8) :
    counts w n (packSum w n v) = packSum w n (fun j => v j % 255) := by
  have h : 255 <<< 2304 < 2^w :=
    (by decide +kernel : 255 <<< 2304 < 2^2314).trans_le (Nat.pow_le_pow_right (by decide) hw)
  rw [counts,filterSlots_eq h (by omega),Nat.add_eq,Nat.mul_eq,Nat.mul_eq,
      show Nat.shiftLeft 1 2288 = 2^2288 by decide +kernel,ones_eq w n (by omega),←packSum_const,←packSum_mul,←packSum_add]
  exact packSum_congr w n (sum_slot hw hv)

end T17.Maps.Walk.Price.Many
#print axioms T17.Maps.Walk.Price.Many.counts_eq
