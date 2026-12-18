import T17.PackedGrid

/-!
A branch-free fast path for the packed row checker. Invalid rows contribute
at least 2^112. The aggregate test rejects such a contribution before
applying the energy threshold, so only valid rows need a semantic proof.
-/
namespace T17.Fast.Guard
open Finset CAP T17.Packed
noncomputable section

def penalize (error value : ℕ) := Nat.add (Nat.shiftLeft error 112) value

theorem clear {a v : ℕ} (h : penalize a v < bad) : a = 0 :=
  let h₁ : a <<< 112 < bad := lt_of_le_of_lt (Nat.le_add_right _ v) h
  by
    rw [Nat.shiftLeft_eq] at h₁
    exact (let hx : a * 2^112 < (2:ℕ)^112 := h₁; by omega)

theorem clean {a v : ℕ} (h : penalize a v < bad) : penalize a v = v := by
  rw [clear h, penalize, Nat.add_eq, show Nat.shiftLeft 0 112 = 0 by decide, zero_add]

def tally (A lo hi hint neg : ℕ) :=
  frcN (Nat.mul lo 12) fun start =>
  frcN (Nat.mul (Nat.sub hi lo) 12) fun count =>
  frcN (slot 64 A (Nat.add hint start)) fun x =>
  frcN (ones 64 count) fun S =>
    let sliced := Nat.land (Nat.shiftRight A (Nat.mul 64 start)) (mask (Nat.mul 64 count))
    let flags := Nat.mul 9223372036854775808 S
    let shifted := Nat.add sliced (Nat.mul (Nat.sub 9223372036854775808 x) S)
    let misses := Nat.sub flags (Nat.land shifted flags)
    let failure := Nat.add (Nat.add (Nat.shiftRight x 63) misses)
      (Nat.add (Nat.sub hi 32) (Nat.sub (Nat.add hint 1) count))
    penalize failure (Nat.sub (Nat.add x 17179869184) neg)

theorem flag_eq {flags shifted : ℕ} (h : flags - (shifted &&& flags) = 0) :
    shifted &&& flags = flags :=
  le_antisymm Nat.and_le_right (Nat.sub_eq_zero_iff_le.mp h)

theorem passed {x lo hi hint z f : ℕ}
    (h : Nat.shiftRight x 63 + (f - Nat.land z f) +
      (hi - 32 + (hint + 1 - (hi-lo)*12)) = 0) :
    (((lo < hi ∧ hi ≤ 32) ∧ hint < (hi-lo)*12) ∧ x < 9223372036854775808) ∧ Nat.land z f = f :=
  let hs : x >>> 63 = 0 := (show Nat.shiftRight x 63 = 0 by omega)
  let hx : x < 2^63 := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp
    ((Nat.shiftRight_eq_div_pow _ _).symm.trans hs)
  ⟨by omega, flag_eq (show f - Nat.land z f = 0 by omega)⟩

theorem tally_eq {A lo hi hint neg : ℕ} (h : tally A lo hi hint neg < bad) :
    tally A lo hi hint neg = block A lo hi hint neg := by
  simp only [tally, force, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h ⊢
  exact (clean h).trans (by
    simp only [block, force, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq,
      Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    exact (if_pos (passed (clear h))).symm)

def amount (cols : ℕ → ℕ) (a b c d e lo hi hint : ℕ) :=
  frcN (negatives a b c d e) fun neg =>
    penalize (Nat.sub (Nat.add (s5 a b c d e) (Nat.mul 2 neg)) 102005473279)
      (frcN (combine cols a b c d e) fun A => tally A lo hi hint neg)

theorem force_cost (s A : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ → ℕ) :
    (frcN s fun z => penalize (p z) (frcN A (f z))) = penalize (p s) (f s A) := rfl

theorem amount_eq {cols : ℕ → ℕ} {a b c d e lo hi hint : ℕ}
    (h : amount cols a b c d e lo hi hint < bad) :
    amount cols a b c d e lo hi hint = contribution cols a b c d e lo hi hint :=
  let hh := force_cost (negatives a b c d e) (combine cols a b c d e)
    (fun neg A => tally A lo hi hint neg)
    (fun neg => ((s5 a b c d e) + 2*neg) - 102005473279)
  let hp := hh.symm.trans_lt h
  by
    rw [contribution_eq]
    exact
      let hq := clear hp
      let hh' := hh.trans (clean hp)
      hh'.trans ((tally_eq (hh'.symm.trans_lt h)).trans (if_pos (by omega)).symm)


def pair (cols : ℕ → ℕ → ℕ) (slots bx hints g₁ g₂ g₃ g₄ g₅ i : ℕ) :=
  frcN (slot 9 address i) fun addr =>
    frcN (slot 4 slots i) fun j =>
      amount (cols j) (slot 40 g₁ addr) (slot 40 g₂ addr)
        (slot 40 g₃ addr) (slot 40 g₄ addr) (slot 40 g₅ addr)
        (Nat.mod (slot 6 bx (Nat.mul 2 i)) 33)
        (Nat.mod (slot 6 bx (Nat.add (Nat.mul 2 i) 1)) 33) (slot 9 hints i)

theorem apply2 (a b : ℕ) (f g : ℕ → ℕ → ℕ) (he : ∀ i j, f i j < bad → f i j = g i j)
    (h : (frcN a fun x => frcN b fun y => f x y) < bad) :
    (frcN a fun x => frcN b fun y => f x y) = (frcN a fun x => frcN b fun y => g x y) :=
  (force_pair a b f).trans
    ((he a b ((force_pair a b f).symm.trans_lt h)).trans (force_pair a b g).symm)

theorem pair_eq (cols : ℕ → ℕ → ℕ) (slots bx hints g₁ g₂ g₃ g₄ g₅ i : ℕ)
    (h : pair cols slots bx hints g₁ g₂ g₃ g₄ g₅ i < bad) :
    pair cols slots bx hints g₁ g₂ g₃ g₄ g₅ i =
      rawPair cols slots bx hints g₁ g₂ g₃ g₄ g₅ i :=
  apply2 (slot 9 address i) (slot 4 slots i)
    (fun addr j => amount (cols j) (slot 40 g₁ addr) (slot 40 g₂ addr)
      (slot 40 g₃ addr) (slot 40 g₄ addr) (slot 40 g₅ addr)
      (Nat.mod (slot 6 bx (Nat.mul 2 i)) 33)
      (Nat.mod (slot 6 bx (Nat.add (Nat.mul 2 i) 1)) 33) (slot 9 hints i))
    (fun addr j => contribution (cols j) (slot 40 g₁ addr) (slot 40 g₂ addr)
      (slot 40 g₃ addr) (slot 40 g₄ addr) (slot 40 g₅ addr)
      (Nat.mod (slot 6 bx (Nat.mul 2 i)) 33)
      (Nat.mod (slot 6 bx (Nat.add (Nat.mul 2 i) 1)) 33) (slot 9 hints i))
    (fun _ _ => amount_eq) h

theorem check_total {f g : ℕ → ℕ} {t : ℕ}
    (h : totalOK (addUp 136 f) t = true)
    (he : ∀ i, f i < bad → f i = g i) :
    totalOK (addUp 136 g) t = true :=
  let hl : addUp 136 f < bad := Eq.mp Nat.blt_eq ((Bool.and_eq_true ..).mp h).1
  let ha : addUp 136 f = addUp 136 g :=
    (addUp_eq _ f).trans ((sum_congr rfl fun i hi => he i
      ((single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi).trans_lt
        ((addUp_eq _ f).symm.trans_lt hl))).trans (addUp_eq _ g).symm)
  ha ▸ h

abbrev PairSum := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

def checkWith (n : ℕ) (p : PairSum) :=
  frcN (biasedGram n 0 9) fun g₁ =>
  frcN (biasedGram n 9 3) fun g₂ =>
  frcN (biasedGram n 12 4) fun g₃ =>
  frcN (biasedGram n 16 3) fun g₄ =>
  frcN (biasedGram n 19 2) fun g₅ =>
    let tr := s5 (diag g₁) (diag g₂) (diag g₃) (diag g₄) (diag g₅)
    frcN (addUp 136 (p g₁ g₂ g₃ g₄ g₅)) fun sum => totalOK sum tr

theorem checkWith_eq (p : PairSum) (n : ℕ) :
    checkWith n p = totalOK (addUp 136 (p (G n 0) (G n 1) (G n 2) (G n 3) (G n 4))) (traceAll n) :=
  forced_check (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)
    (fun a b c d e => addUp 136 (p a b c d e))

def fast (cols : ℕ → ℕ → ℕ) (slots bx hints n : ℕ) :=
  checkWith n (pair cols slots bx hints)

theorem fast_sound {cols : ℕ → ℕ → ℕ} {slots bx hints n : ℕ}
    (h : fast cols slots bx hints n = true) : rawCheck cols slots bx hints n = true :=
  let hn := checkWith_eq (pair cols slots bx hints) n
  let ho : rawCheck cols slots bx hints n = _ :=
    checkWith_eq (rawPair cols slots bx hints) n
  ho.trans (check_total (hn.symm.trans h)
    (pair_eq cols slots bx hints (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)))

end
end T17.Fast.Guard
