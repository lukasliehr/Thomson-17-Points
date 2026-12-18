import T17.PackedGuard
import T17.PackedCoverage

/-! Fast evaluation of a family of price rows sharing columns and support.
The row expressions and fixed box coordinates are optimization hints.
The final theorem goes back to the original, unchanged Catalog.good. -/

noncomputable section
namespace T17.Speed
open T17.Fast CAP

abbrev Linear := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def signed (cols : ℕ → ℕ) (j : ℕ) : ℤ :=
  (cols j : ℤ) - 268435456 * (ones 64 384 : ℤ)

def constant (cols : ℕ → ℕ) : ℤ :=
  4611686018427387904 * (ones 64 384 : ℤ) + 1073741824 * signed cols 0 -
    17179869184 * (signed cols 1 + signed cols 2 + signed cols 3 + signed cols 4 + signed cols 5)

def value (cols : ℕ → ℕ) (a b c d e : ℕ) : ℤ :=
  constant cols + a * signed cols 1 + b * signed cols 2 +
  c * signed cols 3 + d * signed cols 4 + e * signed cols 5

theorem sub_toNat (p n : ℕ) : Nat.sub p n = ((p:ℤ)-n).toNat := by rw [Nat.sub_eq]; omega

theorem value_eq (cols : ℕ → ℕ) (a b c d e : ℕ) :
    combine cols a b c d e = (value cols a b c d e).toNat := by
  rw [combine, sub_toNat]
  simp only [Nat.mul_eq, Nat.add_eq, s5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    value, constant, signed]
  exact congrArg Int.toNat (by ring)

/-- Invalid data are charged before the final threshold check. The
high-bit test is exactly the one used in PackedGuard.lean. -/
def payment (A a b c d e lo hi h : ℕ) : ℕ :=
  let neg := Nat.add (Nat.add (Nat.sub 17179869184 a) (Nat.sub 17179869184 b))
    (Nat.add (Nat.sub 17179869184 c) (Nat.add (Nat.sub 17179869184 d) (Nat.sub 17179869184 e)))
  let s := Nat.add (Nat.add a b) (Nat.add c (Nat.add d e))
  let start := Nat.mul 12 lo
  let count := Nat.mul (Nat.sub hi lo) 12
  let x := Nat.land (Nat.shiftRight A (Nat.mul 64 (Nat.add h start))) 18446744073709551615
  let S := ones 64 count
  let flags := Nat.mul 9223372036854775808 S
  let sliced := Nat.land (Nat.shiftRight A (Nat.mul 768 lo)) (mask (Nat.mul 64 count))
  let shifted := Nat.add sliced (Nat.mul (Nat.sub 9223372036854775808 x) S)
  let misses := Nat.sub flags (Nat.land shifted flags)
  let fail := Nat.add (Nat.sub (Nat.add s (Nat.mul 2 neg)) 102005473279)
    (Nat.add (Nat.add (Nat.shiftRight x 63) misses)
      (Nat.add (Nat.sub hi 32) (Nat.sub (Nat.add h 1) count)))
  Nat.add (Nat.shiftLeft fail 112) (Nat.sub (Nat.add x 17179869184) neg)

theorem payment_eq_aux (A a b c d e lo hi h : ℕ) :
    payment A a b c d e lo hi h =
      Guard.penalize (Nat.sub (Nat.add (s5 a b c d e) (Nat.mul 2 (negatives a b c d e))) 102005473279)
        (Guard.tally A lo hi h (negatives a b c d e)) := by
  simp only [Guard.tally, Fast.force, Guard.penalize, payment,
    s5, negatives, slot, Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.land_eq, Nat.shiftRight_eq, show ∀ a b, Nat.shiftLeft a b = a * 2 ^ b from Nat.shiftLeft_eq,
    show mask 64 = 18446744073709551615 by decide, Nat.mul_comm lo 12,
    show 64 * (12 * lo) = 768 * lo by ring, Nat.add_mul, Nat.add_assoc]

theorem payment_eq (cols : ℕ → ℕ) (a b c d e lo hi h : ℕ) :
    payment (combine cols a b c d e) a b c d e lo hi h =
      Guard.amount cols a b c d e lo hi h :=
  (payment_eq_aux _ _ _ _ _ _ _ _ _).trans
    (Guard.force_cost (negatives a b c d e) (combine cols a b c d e)
      (fun neg A => Guard.tally A lo hi h neg)
      (fun neg => Nat.sub (Nat.add (s5 a b c d e) (Nat.mul 2 neg)) 102005473279)).symm

theorem mask_slot (x m b i : ℕ) (h : Nat.land x m = b) (hm : slot 6 m i = 63) :
    slot 6 x i = slot 6 b i := by
  simp only [← h, slot, Nat.land_eq, Nat.shiftRight_eq, Nat.shiftRight_and_distrib,
    Nat.and_assoc] at hm ⊢
  rw [hm]
  rfl

def fixed (m i : ℕ) := Nat.beq (slot 6 m i) 63
def coord (m b x i : ℕ) := if fixed m i then Nat.mod (slot 6 b i) 33 else Nat.mod (slot 6 x i) 33

theorem coord_eq {m b x : ℕ} (h : Nat.land x m = b) (i : ℕ) :
    coord m b x i = Nat.mod (slot 6 x i) 33 := by
  unfold coord
  split_ifs with ht
  · exact congrArg (fun t => Nat.mod t 33) (mask_slot _ _ _ _ h (Nat.eq_of_beq_eq_true ht)).symm
  · rfl

abbrev UnitCost := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
abbrev Pay := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def runP (fn : Pay) (L : ℕ → Linear) (j a b c d e lo hi h : ℕ) : ℕ :=
  fn (L j a b c d e) a b c d e lo hi h

def generic (f : UnitCost) (slots mask word x hints g₁ g₂ g₃ g₄ g₅ i : ℕ) :=
  let p := slot 9 address i
  let j := slot 4 slots i
  f j (slot 40 g₁ p) (slot 40 g₂ p) (slot 40 g₃ p) (slot 40 g₄ p) (slot 40 g₅ p)
    (coord mask word x (Nat.mul 2 i))
    (coord mask word x (Nat.add (Nat.mul 2 i) 1)) (slot 9 hints i)

theorem gen_eq (fn : Pay) (L : ℕ → Linear) (slots m w x hints a b c d e i : ℕ) :
    generic (runP fn L) slots m w x hints a b c d e i =
    let addr := slot 9 address i
    let j := slot 4 slots i
    let g₁ := slot 40 a addr
    let g₂ := slot 40 b addr
    let g₃ := slot 40 c addr
    let g₄ := slot 40 d addr
    let g₅ := slot 40 e addr
    fn (L j g₁ g₂ g₃ g₄ g₅) g₁ g₂ g₃ g₄ g₅
      (coord m w x (Nat.mul 2 i)) (coord m w x (Nat.add (Nat.mul 2 i) 1))
      (slot 9 hints i) := rfl

def fastPair (L : ℕ → Linear) := generic (runP payment L)

theorem specialization {L : Linear} {cols : ℕ → ℕ}
    (hL : ∀ a b c d e, L a b c d e = combine cols a b c d e)
    (a b c d e lo hi h lo' hi' : ℕ) (hl : lo = lo') (hu : hi = hi') :
    payment (L a b c d e) a b c d e lo hi h = Guard.amount cols a b c d e lo' hi' h := by
  rw [hl, hu, hL, payment_eq]

theorem fastPair_eq {L : ℕ → Linear} {u : Catalog} {m w : ℕ}
    (hL : ∀ j a b c d e, L j a b c d e = combine (u.cols j) a b c d e)
    (x hints g₁ g₂ g₃ g₄ g₅ i : ℕ) (hx : Nat.land x m = w) :
    fastPair L u.slots m w x hints g₁ g₂ g₃ g₄ g₅ i =
    Guard.pair u.cols u.slots x hints g₁ g₂ g₃ g₄ g₅ i := by
  let p := slot 9 address i
  let j := slot 4 u.slots i
  let f := fun t k => Guard.amount (u.cols k) (slot 40 g₁ t) (slot 40 g₂ t) (slot 40 g₃ t)
      (slot 40 g₄ t) (slot 40 g₅ t) (Nat.mod (slot 6 x (Nat.mul 2 i)) 33)
      (Nat.mod (slot 6 x (Nat.add (Nat.mul 2 i) 1)) 33) (slot 9 hints i)
  exact (gen_eq payment L u.slots m w x hints g₁ g₂ g₃ g₄ g₅ i).trans ((specialization (hL j) (slot 40 g₁ p) (slot 40 g₂ p) (slot 40 g₃ p)
    (slot 40 g₄ p) (slot 40 g₅ p) _ _ (slot 9 hints i) _ _ (coord_eq hx (Nat.mul 2 i))
    (coord_eq hx (Nat.add (Nat.mul 2 i) 1))).trans (force_pair p j f).symm)

end T17.Speed

