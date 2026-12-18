import T17.MapPriceManyCount

/-! The histogram is folded modulo a Mersenne number. A second, short
product with reversed price jumps recovers the exact scalar cost. -/
noncomputable section
open CAP T17.Labels T17.Drawing Finset
namespace T17.Maps.Walk.Price.Many
set_option maxHeartbeats 2000000

def expand (n s : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if s ≤ i ∧ i-s < n then f (i-s) else 0

theorem expand_eq {n s : ℕ} (h : s ≤ n) (f : ℕ → ℕ) :
    packSum 64 (2*n) (expand n s f) = 2^(64*s)*packSum 64 n f := by
  have lo : packSum 64 s (expand n s f) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [expand,not_le.mpr (mem_range.mp hi)]
  rw [packSum_split 64 s _ _ (by omega),lo,zero_add,
    packSum_split 64 n (2*n-s) _ (by omega)]
  have hi : packSum 64 (2*n-s-n) (fun j => expand n s f (j+n+s)) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [expand]
  rw [hi,mul_zero,add_zero]
  apply congrArg (2^(64*s) * ·)
  exact packSum_congr _ _ fun i hi => by simp [expand,hi]

def reverse (n : ℕ) (g : ℕ → ℕ) :=
  ∑ i ∈ range n, g i * 2^(64*(n-1-i))

theorem dot {n : ℕ} (hn : 0 < n) (hs : n ≤ 70) {f g : ℕ → ℕ}
    (hf : ∀ i, f i < 256) (hg : ∀ i, i < n → g i < 2^48) :
    slot 64 (reverse n g * packSum 64 n f) (n-1) = ∑ i ∈ range n, g i * f i := by
  let t (i j : ℕ) := g i * expand n (n-1-i) f j
  have h : reverse n g * packSum 64 n f =
      packSum 64 (2*n) (fun j => ∑ i ∈ range n, t i j) := by
    rw [reverse,sum_mul,packSum_sum 64 (2*n) (range n) t]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc,←expand_eq (show n-1-i ≤ n by omega),←packSum_mul]
  have hb (j : ℕ) (_ : j < 2*n) : ∑ i ∈ range n, t i j < 2^64 := by
    have le : ∑ i ∈ range n, t i j ≤ ∑ _i ∈ range n, 2^48 * 256 := by
      refine sum_le_sum fun i hi => Nat.mul_le_mul (hg i (mem_range.mp hi)).le ?_
      rw [expand]
      split
      · exact (hf _).le
      · exact Nat.zero_le _
    simp only [sum_const,card_range,smul_eq_mul] at le
    omega
  rw [h,slot_packSum _ _ _ hb _ (by omega)]
  refine sum_congr rfl fun i hi => ?_
  have a : i < n := mem_range.mp hi
  simp only [t,expand,show n-1-(n-1-i)=i by omega,show n-1-i ≤ n-1 by omega,a,
    and_self,if_true]

set_option maxHeartbeats 160000 in
theorem squash {n q : ℕ} (hn : 0 < n) {f : ℕ → ℕ} (hf : ∀ i, f i < 256) :
    packSum (64*(q*n+1)) n f % (2^(64*n)-1) = packSum 64 n f := by
  let b := (2:ℕ)^(64*n)
  have hb : b ≡ 1 [MOD b-1] := by
    have h : 0 < b := Nat.two_pow_pos _
    exact (Nat.modEq_iff_dvd' h).mpr (dvd_refl _) |>.symm
  have h : (2:ℕ)^(64*(q*n+1)) ≡ 2^64 [MOD b-1] := by
    rw [show 64*(q*n+1) = 64*n*q+64 by ring,pow_add,pow_mul (2:ℕ) (64*n) q]
    simpa only [one_pow,one_mul] using (hb.pow q).mul_right (2^64)
  have heq : packSum (64*(q*n+1)) n f ≡ packSum 64 n f [MOD b-1] := by
    unfold packSum Nat.ModEq
    rw [sum_nat_mod,sum_nat_mod (range n) (b-1) (fun i => f i * 2^(64*i))]
    refine congrArg (· % (b-1)) (sum_congr rfl fun i _ => ?_)
    rw [pow_mul (2:ℕ) (64*(q*n+1)) i,pow_mul (2:ℕ) 64 i]
    exact (h.pow i).mul_left (f i)
  have bound : packSum 64 n f < b-1 := by
    have le : packSum 64 n f + 1 ≤ packSum 64 n (fun i => f i + 1) := by
      rw [packSum_add]
      apply Nat.add_le_add_left
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [packSum_succ]
      exact Nat.le_add_right _ _
    have hi : packSum 64 n (fun i => f i + 1) < b :=
      packSum_lt _ _ _ fun i _ => by have := hf i; omega
    omega
  exact Eq.trans heq (Nat.mod_eq_of_lt bound)

end T17.Maps.Walk.Price.Many
#print axioms T17.Maps.Walk.Price.Many.dot
