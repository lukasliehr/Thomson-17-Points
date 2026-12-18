import T17.RankSupport
import T17.InnerAccount

/-!
# Section 10, recounting the shares of a pair

A third label contributes one of three values depending on the number
of other contacts. The incidence expansion below derives the coefficients
of the three values from the graph bits. This includes the subtraction
of the two forbidden third labels.
-/

noncomputable section
namespace T17.Rank
open Finset Labels

theorem edge_swap (q : ℕ) (i j : Label) : edge q i j = edge q j i := by
  rcases lt_trichotomy i.val j.val with h|h|h
  · simp [edge, Nat.blt_eq, h, h.asymm]
  · simp [edge, h]
  · simp [edge, Nat.blt_eq, h, h.asymm]

theorem edge_diag (q : ℕ) (i : Label) : edge q i i = false := by simp [edge]

private theorem fold_sum (f : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i s => Nat.add s (f i)) n =
      ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + f n) ih

theorem degree_eq (q : ℕ) (i : Label) : degree q i = ∑ k, (edge q i k).toNat := by
  simpa [vertex, Nat.mod_eq_of_lt (Fin.isLt _)] using!
    fold_sum (fun k => (edge q i (vertex k)).toNat) 17

theorem common_eq (q : ℕ) (i j : Label) :
    common q i j = ∑ k, (edge q i k && edge q j k).toNat := by
  simpa [vertex, Nat.mod_eq_of_lt (Fin.isLt _)] using!
    fold_sum (fun k => (edge q i (vertex k) && edge q j (vertex k)).toNat) 17

theorem incidence_term (a b : Bool) (f : ℕ → ℝ) :
    f (a.toNat + b.toNat) = f 0 + ((a.toNat : ℝ) + b.toNat) * (f 1 - f 0) +
       ((a && b).toNat : ℝ) * (f 2 - 2*f 1 + f 0) := by
  cases a <;> cases b <;> norm_num
  ring

theorem incidence (q : ℕ) {i j : Label} (hne : i ≠ j) (f : ℕ → ℝ) :
    let e := ((edge q i j).toNat : ℝ)
    let d := ((degree q i + degree q j : ℕ) : ℝ)
    let c := (common q i j : ℝ)
    (∑ k, if i ≠ k ∧ j ≠ k then f ((edge q i k).toNat + (edge q j k).toNat) else 0) =
      (15 - d + 2*e + c)*f 0 + (d - 2*e - 2*c)*f 1 + c*f 2 :=
  let z := f (edge q i j).toNat
  have hz : z = f 0 + (edge q i j).toNat * (f 1 - f 0) := by
    unfold z
    cases edge q i j <;> simp
  have point (k : Label) :
      (if i ≠ k ∧ j ≠ k then f ((edge q i k).toNat + (edge q j k).toNat) else 0) =
      f ((edge q i k).toNat + (edge q j k).toNat) - (if i = k then z else 0) -
        (if j = k then z else 0) :=
    if hi : i = k then by simp [← hi, hne.symm, edge_diag, edge_swap q j i, z]
    else if hj : j = k then by simp [← hj, hne, edge_diag, z] else by simp [hi,hj]
  by
    simp only [point]
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, if_true, incidence_term,
      sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, hz,
      degree_eq, common_eq, Nat.cast_add, Nat.cast_sum, show Fintype.card Label = 17 by decide]
    ring

structure ValidCounts (q : ℕ) : Prop where
  deg : ∀ i, 4 ≤ degree q i ∧ degree q i ≤ 6
  adj : ∀ i j, i < j → edge q i j = true → common q i j ≤ 2

theorem common_le (q : ℕ) (i j : Label) : common q i j ≤ degree q i := by
  rw [degree_eq, common_eq]
  exact sum_le_sum fun k _ => by cases edge q i k <;> cases edge q j k <;> decide

theorem common_plus (q : ℕ) (i j : Label) :
    common q i j + (edge q i j).toNat ≤ degree q i :=
  have ht (k : Label) :
      (edge q i k && edge q j k).toNat + (if j = k then (edge q i j).toNat else 0)
        ≤ (edge q i k).toNat :=
    if h : j = k then by simp [← h, edge_diag]
    else by simp [h]; cases edge q i k <;> cases edge q j k <;> decide
  by simpa [common_eq, degree_eq, sum_add_distrib] using! sum_le_sum (s := univ) (fun i _ => ht i)

theorem common_swap (q : ℕ) (i j : Label) : common q i j = common q j i := by
  simp only [common_eq, Bool.and_comm (edge q i _) (edge q j _)]


variable {q : ℕ} {i j : Label}

private theorem decodeNat :
    ∀ e : Fin 2, ∀ d : Fin 13, ∀ c : Fin 7,
      8 ≤ d.val → c.val ≤ 6 - 4*e.val → 2*(e.val+c.val) ≤ d.val →
      let v := 35*e.val + 7*(d.val-8) + c.val
      v < 70 ∧ Shares.valid v = true ∧ v / 35 = e.val ∧
      v % 35 / 7 + 8 = d.val ∧ v % 7 = c.val := by decide +kernel

theorem ValidCounts.decode (h : ValidCounts q) (hij : i < j) :
    let v := pairType q i j
    v < 70 ∧ Shares.valid v = true ∧
    v / 35 = (edge q i j).toNat ∧
    v % 35 / 7 + 8 = degree q i + degree q j ∧
    v % 7 = common q i j :=
  have hi := h.deg i
  have hj := h.deg j
  have hc := common_le q i j
  have ha := h.adj i j hij
  have hi' := common_plus q i j
  have hj' : common q i j + (edge q i j).toNat ≤ degree q j := by
    simpa only [common_swap q j i, edge_swap q j i] using common_plus q j i
  decodeNat ⟨(edge q i j).toNat, by cases edge q i j <;> decide⟩
    ⟨degree q i + degree q j, by omega⟩ ⟨common q i j, by omega⟩
    (by simp only; omega) (by cases he : edge q i j <;> simp [he] at ha ⊢ <;> omega)
    (by simp only; omega)

def Shares.bonus (s : Shares) (q : ℕ) (Y : Config) (i j k : Label) : ℝ :=
  let e := (edge q i j).toNat
  let r := (edge q i k).toNat + (edge q j k).toNat
  Poly.value (s.share e r) (Poly.arg (pairType q i j) (G Y i j)) / 2^49

theorem Shares.recount (s : Shares) (Y : Config) (hc : ValidCounts q) (hij : i < j) :
    s.price (pairType q i j) (G Y i j) = - Inner.shareSum (s.bonus q Y) i j :=
  let ⟨_,_,he,hd,hn⟩ := hc.decode hij
  have ht := incidence q hij.ne
    (fun r => Poly.value (s.share (edge q i j).toNat r) (Poly.arg (pairType q i j) (G Y i j)) / 2^49)
  by
    simpa only [Shares.coeff_identity, he, hd, hn, Shares.bonus, Inner.shareSum] using!
      (congrArg Neg.neg ht).symm

theorem Shares.credits (s : Shares) (Y : Config) (hc : ValidCounts q) :
    Packed.pairs (fun i j => s.price (pairType q i j) (G Y i j)) =
      -Inner.triples (Inner.shares (s.bonus q Y)) := by
  rw [← Inner.share_identity]
  simp only [Packed.pairs, Inner.pairs, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if h : i < j then by simpa only [if_pos h] using s.recount Y hc h else by simp [h]

end T17.Rank

