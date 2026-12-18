import T17.RankDirectIncome

/-!
# C10, final strict exclusion using a difference of two Gram matrices

Every accepted ticket gives an energy exclusion on the same graph domains
as the original eigenvector test. The choice of P, N and the proposed
interval indices is immaterial to the proof.
-/
noncomputable section
namespace T17.Rank.Direct
open CAP Fast
open T17.Packed (pairs)

private theorem strict (p a b d : ℕ) (h : enough p a b d = true) :
    ((a : ℝ)+b) / 2^24 ≤ 17 ∧
      0 < ((p:ℝ)-charges)/2^38 - ((a:ℝ)^2+(b:ℝ)^2+2*(d:ℝ)^2)/2^48/2 +
        (17 - ((a : ℝ)+b)/2^24)^2/6 :=
  have hh : a + b ≤ target ∧
      6144*charges + 3*(a*a+b*b+2*(d*d)) <
        6144*p+(target-(a+b))*(target-(a+b)) :=
    let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    ⟨Nat.le_of_ble_eq_true h1,Nat.blt_eq.mp h2⟩
  have he : (target:ℝ) = 17*2^24 := by norm_num [show target = 17*2^24 by decide]
  have h1 := (Nat.cast_le (α := ℝ)).mpr hh.1
  have h2 := (Nat.cast_lt (α := ℝ)).mpr hh.2
  by
    simp only [Nat.cast_sub hh.1,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,he] at h1 h2
    exact ⟨by linarith only [h1],by linarith only [h2]⟩

private theorem net_eq {r : Ticket} (hv : valid r.factor = true) :
    ((revenue r : ℝ)-charges)/2^38 =
      supportUnit * 107881513663 + pairs (charged r) + Matrix.trace (Z r.factor) - 17/2 := by
  rw [charge_total,diagonal_total hv]
  have he : revenue r = 107881513663 + prices r + diagonal r.factor*2^14 :=
    congrArg (Nat.add (Nat.add 107881513663 (prices r))) (Nat.shiftLeft_eq (diagonal r.factor) 14)
  have hg : charges = 136*Bin.offset + (17*Bin.biasZ*2^14+17*2^37) := by decide +kernel
  rw [he,hg]
  push_cast
  unfold supportUnit
  ring

theorem exclusion {r : Ticket} (hc : test r = true) : Record.Eliminated r.graph := by
  intro Y ha hd hh
  obtain ⟨hv,ht⟩ := Bool.and_eq_true_iff.mp hc
  have h₁ := strict (revenue r) (first r.factor 0) (first r.factor 1) (cross r.factor) ht
  have h₂ : Matrix.trace (M r.factor) ≤ 17 := (trace_M hv).trans_le h₁.1
  have h₃ := direct_bound ha (supports_ticket hv hd) h₂
  rw [trace_MM hv, trace_M hv] at h₃
  have hp := h₁.2
  rw [net_eq hv] at hp
  unfold Shares.histogram at hh
  linarith only [Record.base_bound,hh,h₃,hp]

theorem discard {xs : List Ticket} (hc : CAP.Enum.allList test xs = true) :
    Fast.Discards (xs.map Ticket.graph) := fun _ hm =>
  let ⟨v,hv,he⟩ := List.mem_map.mp hm
  he ▸ exclusion ((CAP.Enum.allList_iff _ _).mp hc v hv)

end T17.Rank.Direct
#print axioms T17.Rank.Direct.discard

