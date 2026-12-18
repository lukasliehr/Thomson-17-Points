import T17.RankDirectInner

/-! Equivalence with the checked rowwise Gram screen. -/
noncomputable section
namespace T17.Rank.Direct.Inner
open CAP CAP.PSD Finset Fast CAP.Enum
set_option exponentiation.threshold 10240
variable {r : Ticket}

theorem income_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*272)) :
    income r = Row.income r := by
  simp only [income,Row.income,addUp_eq]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    cost_eq hv hx (i.isLt.trans j.isLt) j.isLt

theorem to_row (h : test r = true) : Row.test r = true := by
  obtain ⟨hg,hx,hv,hc⟩ : Nat.blt r.graph (Nat.shiftLeft 1 138) = true ∧
      Nat.blt r.factor (Nat.shiftLeft 1 9792) = true ∧ valid r.factor = true ∧
      enough (Nat.add (Nat.add 107881513663 (income r)) (Nat.shiftLeft (Row.diag r) 14))
        (first r.factor 0) (first r.factor 1) (cross r.factor) = true := by
    simpa only [test,Bool.and_eq_true] using h
  have he : r.factor < 2^(w*272) := (Nat.blt_eq.mp hx).trans_eq (Nat.one_shiftLeft _)
  rw [income_eq hv he] at hc
  exact Bool.and_eq_true_iff.mpr ⟨hg,Bool.and_eq_true_iff.mpr
    ⟨hx,Bool.and_eq_true_iff.mpr ⟨hv,hc⟩⟩⟩

theorem discard {xs : List Ticket} (hc : CAP.Enum.allList test xs = true) :
    Fast.Discards (xs.map Direct.Ticket.graph) := Row.discard
  ((allList_iff _ _).mpr fun r hr => to_row ((allList_iff _ _).mp hc r hr))

end T17.Rank.Direct.Inner
#print axioms T17.Rank.Direct.Inner.discard
