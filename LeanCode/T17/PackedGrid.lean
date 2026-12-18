import T17.PackedFastEnergy

/-! Five-degree comparisons for arbitrary grids. A family of identical
root cells can reuse its Bernstein tables throughout all the labelled
jobs, including the upper bands. -/
namespace T17.Fast

open Finset CAP T17.Packed T17.Trees

noncomputable section

structure Catalog where
  cols : ℕ → ℕ → ℕ
  slots : ℕ

def Catalog.atPair (u : Catalog) (p : Pair) := u.cols (slot 4 u.slots p.val)

def Catalog.table (u : Catalog) : Table 5 where
  rows := 12
  coeff p j k := unpack (u.atPair p (lookup k)) j
  column p k := signed (u.atPair p) k

def rawPair (cols : ℕ → ℕ → ℕ) (slots bx hints g₁ g₂ g₃ g₄ g₅ i : ℕ) :=
  frcN (slot 9 address i) fun addr =>
    frcN (slot 4 slots i) fun j =>
      contribution (cols j) (slot 40 g₁ addr) (slot 40 g₂ addr)
        (slot 40 g₃ addr) (slot 40 g₄ addr) (slot 40 g₅ addr)
        (Nat.mod (slot 6 bx (Nat.mul 2 i)) 33)
        (Nat.mod (slot 6 bx (Nat.add (Nat.mul 2 i) 1)) 33) (slot 9 hints i)

def rawCheck (cols : ℕ → ℕ → ℕ) (slots bx hints n : ℕ) :=
  frcN (biasedGram n 0 9) fun g₁ =>
  frcN (biasedGram n 9 3) fun g₂ =>
  frcN (biasedGram n 12 4) fun g₃ =>
  frcN (biasedGram n 16 3) fun g₄ =>
  frcN (biasedGram n 19 2) fun g₅ =>
    let tr := s5 (diag g₁) (diag g₂) (diag g₃) (diag g₄) (diag g₅)
    frcN (addUp 136 (rawPair cols slots bx hints g₁ g₂ g₃ g₄ g₅)) fun sum =>
      totalOK sum tr

namespace Catalog

def costs (u : Catalog) (bx hints n : ℕ) :=
  rawPair u.cols u.slots bx hints (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)

theorem recode (u : Catalog) (bx hints n : ℕ) :
    rawCheck u.cols u.slots bx hints n =
    totalOK (addUp 136 (u.costs bx hints n)) (traceAll n) :=
  forced_check (G n 0) (G n 1) (G n 2) (G n 3) (G n 4)
    (fun a b c d e => addUp 136 (rawPair u.cols u.slots bx hints a b c d e))

theorem peel (u : Catalog) (bx hints n : ℕ) (i j : Label) (hij : i < j) :
    let p := index i j
    let v := gAt n i j
    u.costs bx hints n p.val =
      contribution (u.atPair p) (v 0) (v 1) (v 2) (v 3) (v 4)
        (V34Batch.box bx p).1.val (V34Batch.box bx p).2.val (slot 9 hints p.val) :=
  let p := index i j
  let h := force_pair (slot 9 address p.val) (slot 4 u.slots p.val)
    (fun addr k => contribution (u.cols k) (slot 40 (G n 0) addr) (slot 40 (G n 1) addr)
      (slot 40 (G n 2) addr) (slot 40 (G n 3) addr) (slot 40 (G n 4) addr)
      (V34Batch.box bx p).1.val (V34Batch.box bx p).2.val (slot 9 hints p.val))
  h.trans (congrArg
    (fun addr => contribution (u.atPair p) (slot 40 (G n 0) addr) (slot 40 (G n 1) addr)
      (slot 40 (G n 2) addr) (slot 40 (G n 3) addr) (slot 40 (G n 4) addr)
      (V34Batch.box bx p).1.val (V34Batch.box bx p).2.val (slot 9 hints p.val))
    (address_ok i j hij))

variable {Y : Config} {g : Grid} {u : Catalog} {bx hints n : ℕ}

theorem nonneg (hs : u.table.Sound g) (p : Pair) (w : Fast.Key → ℤ)
    (hw : ∑ k, |w k| < 2^34) : 0 ≤ fieldSum (u.atPair p) w :=
  let he : fieldSum (u.atPair p) w = combined 384 (u.table.coeff p) w :=
    eval_eq hs p w
  le_trans (Nat.cast_nonneg _) (he.trans (combined_eq ⟨hs.bound p, hw⟩)).ge

theorem part_bound (hs : u.table.Sound g) (hb : Contains g (chords Y) (V34Batch.box bx))
    (h : ∀ p : Pair, u.costs bx hints n p.val < bad) (i j : Label) (hij : i < j) :
    (certificateValue (u.costs bx hints n) i j : ℝ) ≤
      (2:ℝ)^26 * (∑ k, (multipliers (F n) i j k : ℝ) * ratios 5 ‖Y i - Y j‖ k) :=
  let p := index i j
  let v := gAt n i j
  let w := weight (v 0) (v 1) (v 2) (v 3) (v 4)
  let he := peel u bx hints n i j hij
  let hh := contribution_sound (show contribution _ _ _ _ _ _ _ _ _ < bad from
    he.symm.trans_lt (h p)) (nonneg hs p w)
  let hint := slot 9 hints p.val
  let b := V34Batch.box bx
  let ho : partOK u.table b p w hint = true :=
    (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr
      ⟨decide_eq_true hh.1, decide_eq_true hh.2.2.1⟩, hh.2.2.2.1⟩
  let hv : certificateValue (u.costs bx hints n) i j = partValue u.table b p w hint :=
    (congrArg (fun z : ℕ => (z:ℤ) - priceOffset) he).trans hh.2.2.2.2
  let hw : w = multipliers (F n) i j := all_weights n i j
  by simpa only [hv, hw, show chords Y p = _ from chords_index Y hij] using
    partOK_sound hs hb p w hint ho

theorem checked (hs : u.table.Sound g) (hy : admissible Y)
    (hb : Contains g (chords Y) (V34Batch.box bx))
    (h : rawCheck u.cols u.slots bx hints n = true) : U < energy Y :=
  let h₁ := total_sound ((recode u bx hints n).symm.trans h)
  energy_leaf hy (by decide : 5 ≤ 8) (part_bound hs hb h₁.1) h₁.2

end Catalog
end
end T17.Fast
