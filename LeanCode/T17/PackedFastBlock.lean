import T17.PackedFastPair

namespace T17.Fast

open CAP T17.Packed

noncomputable section

theorem slice_fast (A start count : ℕ) :
    Nat.land (Nat.shiftRight A (64 * start)) (mask (64 * count)) =
      slice A start count := by
  change (A >>> (64 * start)) &&& mask (64 * count) = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, slice]

theorem slot_slice (A start count hint : ℕ) (hh : hint < count) :
    slot 64 (slice A start count) hint = slot 64 A (hint + start) := by
  rw [slice, slot_mod 64 _ count hint hh, slot_div, add_comm]

def priceOffset : ℤ := 2^62 + 2^34

theorem block_sound {A lo hi hint neg : ℕ} (hne : neg ≤ 2^34)
    (h : block A lo hi hint neg < bad) :
    lo < hi ∧ hi ≤ 32 ∧ rowOK 384 (lo*12) ((hi-lo)*12) hint (A:ℤ) = true ∧
    (block A lo hi hint neg : ℤ) - priceOffset =
      lower (A:ℤ) (lo*12) hint - neg := by
  simp only [block, force, slice_fast, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq,
    Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h ⊢
  split_ifs with hit
  · exact
      let ⟨⟨⟨⟨hlo,hhi⟩,hh⟩,hx⟩,hm⟩ := hit
      let ho : rowOK 384 (lo * 12) ((hi - lo) * 12) hint ↑A = true := by
        simp only [rowOK, minOK, Bool.and_eq_true, decide_eq_true_eq,
          Int.toNat_natCast, slot_slice _ _ _ _ hh, beq_iff_eq]
        exact ⟨by omega, ⟨hh, hx⟩, hm⟩
      ⟨hlo, hhi, ho, by
        simp only [priceOffset, lower, Int.toNat_natCast]
        omega⟩
  · exact (lt_irrefl bad (by simpa only [if_neg hit] using h)).elim

theorem forced_test (s : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) :
    (frcN s fun neg => if p neg then frcN (f neg) (g neg) else bad) =
      if p s then g s (f s) else bad := by
  simp only [force]

theorem contribution_eq (cols : ℕ → ℕ) (a b c d e lo hi hint : ℕ) :
    contribution cols a b c d e lo hi hint =
    if (s5 a b c d e) + 2*(negatives a b c d e) < 102005473280 then
      block (combine cols a b c d e) lo hi hint (negatives a b c d e) else bad :=
  let he := forced_test (negatives a b c d e)
    (fun x => Nat.blt (Nat.add (s5 a b c d e) (Nat.mul 2 x)) 102005473280)
    (fun _ => combine cols a b c d e) (fun x A => block A lo hi hint x)
  he.trans (if_congr (Iff.of_eq Nat.blt_eq) rfl rfl)

theorem contribution_sound {cols : ℕ → ℕ} {a b c d e lo hi hint : ℕ}
    (h : contribution cols a b c d e lo hi hint < bad)
    (hp : ∑ k, |weight a b c d e k| < 2^34 → 0 ≤ fieldSum cols (weight a b c d e)) :
    let w := weight a b c d e
    let z := fieldSum cols w
    lo < hi ∧ hi ≤ 32 ∧ ∑ k, |w k| < 2^34 ∧
    rowOK 384 (lo*12) ((hi-lo)*12) hint z = true ∧
    (contribution cols a b c d e lo hi hint : ℤ) - priceOffset =
      lower z (lo*12) hint + loss w := by
  rw [contribution_eq] at h ⊢
  split_ifs at h ⊢ with ht
  · exact
      let hab := budget ht
      let z := block_sound hab.2 h
      let hc := combine_eq cols a b c d e (hp hab.1)
      ⟨z.1, z.2.1, hab.1, by rw [← hc]; exact z.2.2.1, by
        rw [← hc, loss_eq, ← sub_eq_add_neg]
        exact z.2.2.2⟩
  · exact (lt_irrefl bad h).elim

end
end T17.Fast
