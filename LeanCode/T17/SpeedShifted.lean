import T17.SpeedGeneric
import CAP.Wsos.Squares

/-! A single precomputed flag word replaces a division for every active row.
Shifting the flag word uses only the low slots of the sum. -/

noncomputable section
namespace T17.Speed.Offset
open CAP Fast T17.Trees

def stripe := ones 64 384
def flags := Nat.mul 9223372036854775808 stripe

theorem small (n : ℕ) : 9223372036854775808 * ones 64 n < 2^(64*n) := by
  rw [repeat_eq (by decide)]
  exact packSum_lt _ _ _ (fun _ _ => by decide)

theorem flags_eq {n : ℕ} (hn : n ≤ 384) :
    Nat.shiftRight flags (Nat.sub 24576 (Nat.mul 64 n)) =
      9223372036854775808 * ones 64 n := by
  simp only [flags, stripe, Nat.mul_eq, Nat.sub_eq, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow,
    repeat_eq (by decide : 0 < 64)]
  rw [show 24576 - 64*n = 64*(384-n) by omega, packSum_div _ _ _ _
    (Nat.sub_le _ _) (fun _ _ => by decide), Nat.sub_sub_self hn]

theorem layer {n : ℕ} (hn : n ≤ 384) (A t : ℕ) :
    Nat.land (Nat.add A (Nat.mul t stripe)) (Nat.shiftRight flags (Nat.sub 24576 (Nat.mul 64 n))) =
    Nat.land (Nat.add (Nat.land A (mask (64*n))) (Nat.mul t (ones 64 n)))
      (Nat.mul 9223372036854775808 (ones 64 n)) := by
  have hs : stripe % 2^(64*n) = ones 64 n := by
    rw [stripe, ones_eq _ _ (by decide : 0 < 64), ones_eq _ _ (by decide : 0 < 64)]
    exact packSum_mod _ _ _ _ hn (fun _ _ => by decide)
  rw [flags_eq hn, Nat.land_eq, Nat.land_eq, Nat.land_eq, Nat.add_eq, Nat.add_eq,
    Nat.mul_eq, Nat.mul_eq, Nat.mul_eq, mask_eq, Nat.and_two_pow_sub_one_eq_mod]
  have h0 : (A + t * stripe) % 2^(64*n) =
      (A % 2^(64*n) + t * ones 64 n) % 2^(64*n) := by
    rw [← hs, Nat.add_mod (A%_) (t * (stripe % _)), Nat.mul_mod_mod, Nat.mod_mod, ← Nat.add_mod]
  exact (CAP.Wsos.and_mod_of_lt _ _ _ (small n)).trans
    ((congrArg (· &&& 9223372036854775808 * ones 64 n) h0).trans
      (CAP.Wsos.and_mod_of_lt _ _ _ (small n)).symm)

def shifted (A a b c d e lo hi h : ℕ) : ℕ :=
  let neg := Nat.add (Nat.add (Nat.sub 17179869184 a) (Nat.sub 17179869184 b))
    (Nat.add (Nat.sub 17179869184 c) (Nat.add (Nat.sub 17179869184 d) (Nat.sub 17179869184 e)))
  let s := Nat.add (Nat.add a b) (Nat.add c (Nat.add d e))
  let start := Nat.mul 12 lo
  let count := Nat.mul (Nat.sub hi lo) 12
  let x := Nat.land (Nat.shiftRight A (Nat.mul 64 (Nat.add h start))) 18446744073709551615
  let markers := Nat.shiftRight flags (Nat.sub 24576 (Nat.mul 64 count))
  let sliced := Nat.shiftRight A (Nat.mul 768 lo)
  let biased := Nat.add sliced (Nat.mul (Nat.sub 9223372036854775808 x) stripe)
  let misses := Nat.sub markers (Nat.land biased markers)
  let fail := Nat.add (Nat.sub (Nat.add s (Nat.mul 2 neg)) 102005473279)
    (Nat.add (Nat.add (Nat.shiftRight x 63) misses)
      (Nat.add (Nat.sub hi 32) (Nat.sub (Nat.add h 1) count)))
  Nat.add (Nat.shiftLeft fail 112) (Nat.sub (Nat.add x 17179869184) neg)

theorem shifted_eq (A a b c d e lo hi h : ℕ) (hhi : hi < 33) :
    shifted A a b c d e lo hi h = payment A a b c d e lo hi h := by
  have ht : Nat.mul (Nat.sub hi lo) 12 ≤ 384 := by
    change (hi-lo)*12 ≤ 384
    omega
  simp only [shifted, payment, layer ht]
  rw [flags_eq ht]
  rfl

theorem row_eq (L : ℕ → Linear) (s m w x y a b c d e i : ℕ) :
    generic (runP shifted L) s m w x y a b c d e i =
    generic (runP payment L) s m w x y a b c d e i := by
  have hb : coord m w x (Nat.add (Nat.mul 2 i) 1) < 33 := by
    unfold coord
    split <;> exact Nat.mod_lt _ (by decide)
  exact (gen_eq shifted L s m w x y a b c d e i).trans
    ((shifted_eq _ _ _ _ _ _ _ _ _ hb).trans (gen_eq payment L s m w x y a b c d e i).symm)

theorem spec {L : ℕ → Linear} {q : Plus → UnitCost → Unrolled} {s m w : ℕ}
    (h : Generic q s m w) : Spec (q Nat.add (runP shifted L)) L s m w :=
  fun x y a b c d e => (h Nat.add (runP shifted L) x y a b c d e).trans
    (addUp_ext (row_eq L s m w x y a b c d e) 136)

end T17.Speed.Offset

