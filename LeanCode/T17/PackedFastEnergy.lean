import T17.PackedFastTable
import T17.PackedFastBridge

/-! Summation over all unordered pairs and the exact trace correction. -/
namespace T17.Fast
open Finset CAP T17.Packed T17.Trees T17.V34Batch

noncomputable section

set_option maxRecDepth 5000
set_option maxHeartbeats 300000
set_option exponentiation.threshold 1800

theorem address_ok : ∀ i j : Label, i < j →
    slot 9 address (index i j).val = i.val + 18*j.val := by decide +kernel

theorem reindex : ∀ p : Pair, (unpair p).1 < (unpair p).2 ∧
    index (unpair p).1 (unpair p).2 = p := by decide +kernel

theorem sum_index (f : Pair → ℤ) :
    ∑ p, f p = pairs (fun i j => f (index i j)) :=
  calc
    _ = ∑ q ∈ (univ : Finset (Label × Label)).filter (fun q => q.1 < q.2),
        f (index q.1 q.2) :=
      sum_bij' (fun p _ => unpair p) (fun q _ => index q.1 q.2)
        (fun p _ => mem_filter.mpr ⟨mem_univ _,(reindex p).1⟩)
        (fun _ _ => mem_univ _)
        (fun p _ => (reindex p).2)
        (fun q hq => unpair_index _ _ (mem_filter.mp hq).2)
        (fun p _ => congrArg f (reindex p).2.symm)
    _ = _ := by
      rw [sum_filter, Fintype.sum_prod_type]
      rfl

def certificateValue (f : ℕ → ℕ) (i j : Label) : ℤ :=
  (f (index i j).val : ℤ) - priceOffset

theorem sum_value (f : ℕ → ℕ) :
    pairs (certificateValue f) = (addUp 136 f : ℤ) - 136 * priceOffset := by
  rw [show certificateValue f = (fun i j => (f (index i j).val : ℤ) - priceOffset) from rfl,
      ← sum_index (fun p => (f p.val : ℤ) - priceOffset), addUp_eq,
      ← Fin.sum_univ_eq_sum_range, sum_sub_distrib]
  simp only [sum_const, card_univ, Pair, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.cast_sum]

theorem total_lt (a b t : ℤ)
    (hz : 7641737018725994393128402944 +
        1000000000 * (627189300842586963968 + 67108864 * b) <
          1000000000 * (a + 97998327891581992960))
    (h : b = 85 * 17179869184 + t) :
    106050404829 * 2^56 < (a - 136 * (2^62+2^34) - 2^26 * t) * 10^9 := by
  omega

theorem total_sound {f : ℕ → ℕ} {n : ℕ} (h : totalOK (addUp 136 f) (traceAll n) = true) :
    (∀ p : Pair, f p.val < bad) ∧
    106050404829 * 2^56 < numerator (F n) (certificateValue f) * 10^9 := by
  rw [totalOK, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
  exact
    let hs : 7641737018725994393128402944 +
        1000000000 * (627189300842586963968 + 67108864 * traceAll n) <
          1000000000 * (addUp 136 f + 97998327891581992960) := h.2
    let hz : (7641737018725994393128402944 : ℤ) +
        1000000000 * (627189300842586963968 + 67108864 * (traceAll n : ℤ)) <
          1000000000 * ((addUp 136 f : ℤ) + 97998327891581992960) := by exact_mod_cast hs
    ⟨fun p => lt_of_le_of_lt
      ((single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr p.isLt)).trans_eq (addUp_eq 136 f).symm) h.1, by
      rw [numerator, sum_value, priceOffset]
      exact total_lt _ _ _ hz (traceAll_cast n)⟩

def part (u : Job) (n : ℕ) : ℕ → ℕ :=
  let r := Nat.shiftRight n 1632
  pair u.word (Nat.land n (mask 1632)) (Nat.shiftRight n 15912)
    (G r 0) (G r 1) (G r 2) (G r 3) (G r 4)

theorem forced_check (a b c d e : ℕ)
    (P : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    (frcN a fun r => frcN b fun s => frcN c fun t => frcN d fun u => frcN e fun v =>
      frcN (P r s t u v) fun sum => totalOK sum (s5 (diag r) (diag s) (diag t) (diag u) (diag v))) =
      totalOK (P a b c d e) (s5 (diag a) (diag b) (diag c) (diag d) (diag e)) := rfl

theorem recode (u : Job) (n : ℕ) :
    Fast.check u.word n = totalOK (addUp 136 (part u n)) (traceAll (Nat.shiftRight n 1632)) := by
  exact forced_check (G (n >>> 1632) 0) (G (n >>> 1632) 1)
    (G (n >>> 1632) 2) (G (n >>> 1632) 3) (G (n >>> 1632) 4)
    (fun a b c d e => addUp 136 (pair u.word (n &&& mask 1632) (n >>> 15912) a b c d e))

def gAt (n : ℕ) (i j : Label) (k : Fin 5) := slot 40 (G n k) (i.val+18*j.val)

theorem weights_ext (f : Fin 5 → ℕ) (g : Fast.Key → ℤ)
    (hn : g none = 2^30) (he : ∀ k, (f k : ℤ) = 17179869184 + g (some k)) :
    weight (f 0) (f 1) (f 2) (f 3) (f 4) = g := by
  funext k
  cases k with
  | none => exact hn.symm
  | some k =>
    have hh : ![f 0,f 1,f 2,f 3,f 4] k = f k := by fin_cases k <;> rfl
    rw [weight, hh, he, add_sub_cancel_left]

theorem all_weights (n : ℕ) (i j : Label) :
    weight (gAt n i j 0) (gAt n i j 1) (gAt n i j 2) (gAt n i j 3) (gAt n i j 4) =
    multipliers (F n) i j :=
  weights_ext (gAt n i j) (multipliers (F n) i j) rfl (fun k => getG n k i j)

theorem force_pair (a b : ℕ) (f : ℕ → ℕ → ℕ) :
    (frcN a fun x => frcN b fun y => f x y) = f a b := rfl

theorem raw_pair (slots bx hints g₁ g₂ g₃ g₄ g₅ i : ℕ) :
    pair slots bx hints g₁ g₂ g₃ g₄ g₅ i =
      contribution (colData (slot 4 slots i)) (slot 40 g₁ (slot 9 address i))
        (slot 40 g₂ (slot 9 address i)) (slot 40 g₃ (slot 9 address i))
        (slot 40 g₄ (slot 9 address i)) (slot 40 g₅ (slot 9 address i))
        (Nat.mod (slot 6 bx (Nat.mul 2 i)) 33)
        (Nat.mod (slot 6 bx (Nat.add (Nat.mul 2 i) 1)) 33)
        (slot 9 hints i) :=
  force_pair (slot 9 address i) (slot 4 slots i)
    (fun addr j => contribution (colData j)
      (slot 40 g₁ addr) (slot 40 g₂ addr) (slot 40 g₃ addr)
      (slot 40 g₄ addr) (slot 40 g₅ addr)
      (Nat.mod (slot 6 bx (Nat.mul 2 i)) 33)
      (Nat.mod (slot 6 bx (Nat.add (Nat.mul 2 i) 1)) 33) (slot 9 hints i))

def current (n : ℕ) := box (Nat.land n (mask 1632))

theorem current_eq (n : ℕ) : current n = box n := by
  rw [current, Nat.land_eq, mask_eq, Nat.and_two_pow_sub_one_eq_mod, box_mask]

theorem peel (u : Job) (n : ℕ) (i j : Label) (hij : i < j) :
    let p := index i j
    let r := Nat.shiftRight n 1632
    let v := gAt r i j
    part u n p.val =
      contribution (u.cols p) (v 0) (v 1) (v 2) (v 3) (v 4)
        (current n p).1.val (current n p).2.val (slot 9 (n >>> 15912) p.val) := by
  simp only [part, raw_pair, address_ok i j hij]
  rfl

theorem part_bound {Y : Config} (u : Job) (n : ℕ)
    (hb : Contains u.grid (chords Y) (box n))
    (h : ∀ p : Pair, part u n p.val < bad) (i j : Label) (hij : i < j) :
    (certificateValue (part u n) i j : ℝ) ≤
      (2:ℝ)^26 * (∑ k, (multipliers (F (Nat.shiftRight n 1632)) i j k : ℝ) * ratios 5 ‖Y i - Y j‖ k) :=
  let hx : Contains u.grid (chords Y) (current n) := (current_eq n).symm ▸ hb
  let he := peel u n i j hij
  let hw := contribution_real u hx (index i j)
    (show contribution _ _ _ _ _ _ _ _ _ < bad from he.symm.trans_lt (h _))
  by
    rw [all_weights, chords_index Y hij] at hw
    simpa only [certificateValue, he] using hw


/-- The accelerated checker still implies a statement about the actual
energy of a real 17-tuple at its claimed box. -/
theorem checked {Y : Config} (u : Job) (n : ℕ) (hy : admissible Y)
    (hb : Contains u.grid (chords Y) (box n))
    (h : Fast.check u.word n = true) : U < energy Y :=
  let hm := total_sound ((recode u n).symm.trans h)
  energy_leaf hy (by decide : 5 ≤ 8) (part_bound u n hb hm.1) hm.2

theorem root_bound {Y : Config} (u : Job) (hy : admissible Y)
    (hb : Contains u.grid (chords Y) full) {ops : List (Op ℕ)}
    (hp : ops.all (test u.word) = true) (hm : fast ops [initial] = true) :
    U < energy Y :=
  lt_of_not_ge fun he => verified (g := u.grid) (x := chords Y) hp hm
    (fun n h hb' => (checked u n hy hb' h).not_ge he) hb

end
end T17.Fast
