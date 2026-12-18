import T17.RankDirectSwaps

/-! Exact simultaneous reversal of all signed Gram factors. -/
noncomputable section
namespace T17.Rank.Direct.Swaps
open CAP CAP.PSD CAP.Enum Fast
set_option exponentiation.threshold 10240

theorem reverse_lane (x i : ℕ) (hi : i < 272) :
    slot w (reverse x) i = slot w x (16*(i/16)+(15-i%16)) := by
  have ht := (allBelow_iff _ _).mp routed i hi
  simp only [transit,Bool.and_eq_true,Nat.beq_eq] at ht
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := ht
  rw [reverse,at_lane _ _ _ h1,at_lane _ _ _ h2,at_lane _ _ _ h3,at_lane _ _ _ h4,h5]

def reflected (x : ℕ) := addUp (fun i => Nat.shiftLeft (flip (u x i)) (Nat.mul 576 i)) 17
def mirror (x k : ℕ) := u (reverse (reflected x)) k

theorem reflected_eq (x : ℕ) : reflected x =
    packSum 576 17 (fun j => flip (u x j)) := by
  rw [reflected,addUp_eq,Fin.sum_univ_eq_sum_range
    (fun i => Nat.shiftLeft (flip (u x i)) (Nat.mul 576 i))]
  simp only [packSum,show ∀ x k, Nat.shiftLeft x k = x * 2^k from Nat.shiftLeft_eq,Nat.mul_eq]

theorem reflected_row {x : ℕ} (hv : valid x = true) {k : ℕ} (hk : k < 17) :
    u (reflected x) k = flip (u x k) := by
  rw [u,reflected_eq]
  exact slot_packSum 576 17 _ (fun j hj => (good_flip (row_ok hv hj)).1) _ hk

theorem mirror_eq {x : ℕ} (hv : valid x = true) {k : ℕ} (hk : k < 17) :
    mirror x k = revP w (flip (u x k)) 16 := by
  have he : mirror x k < 2^(w*16) := slot_lt 576 _ _
  rw [revP_eq]
  refine (packSum_slot w 16 _ he).symm.trans (packSum_congr _ _ ?_)
  intro i hi
  have hs : 16*((16*k+i)/16)+(15-(16*k+i)%16) = 16*k+(15-i) := by omega
  rw [mirror,Row.row_slot _ _ _ hi,reverse_lane _ _ (by omega),hs,
    ← Row.row_slot _ _ _ (by omega),reflected_row hv hk]

def spread (x k : ℕ) :=
  let y := flip (u x k)
  let full := Nat.mul 3221225472 (ones Row.stride 17)
  let neg := Nat.mul 8192 (Nat.add (Row.grasp (Nat.mul x (ones w 16)))
      (Nat.mul (dotP w 16 y (ones w 16)) (ones Row.stride 17)))
  Nat.sub (Nat.add (Row.grasp (Nat.mul x (mirror x k))) full) neg

theorem spread_eq {x : ℕ} (hv : valid x = true) {k : ℕ} (hk : k < 17) :
    spread x k = Row.spread x k := by
  simp only [spread,Row.spread,mirror_eq hv hk]

end T17.Rank.Direct.Swaps
