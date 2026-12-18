import T17.RankDirectBid

/-! C10 signed Gram checker with simultaneous products and arithmetic pricing. -/
noncomputable section
namespace T17.Rank.Direct.Row
open CAP CAP.PSD Finset Fast CAP.Enum
set_option exponentiation.threshold 10240

def cost (r : Ticket) (i j : ℕ) :=
  frcN (Wide.classify r.graph i j) fun t =>
    bid (slot stride (spread r.factor j) i)
      (slot 144 (Jump.select t) (slot 9 r.hint (Nat.add (Nat.mul 17 i) j)))
def income (r : Ticket) := addUp (fun j => addUp (fun i => cost r i j) j) 17
def diag (r : Ticket) := addUp (fun i => slot stride (spread r.factor i) i) 17
def compare (r : Ticket) :=
  let p := Nat.add (Nat.add 107881513663 (income r)) (Nat.shiftLeft (diag r) 14)
  valid r.factor && enough p (first r.factor 0) (first r.factor 1) (cross r.factor)
def test (r : Ticket) :=
  Nat.blt r.graph (Nat.shiftLeft 1 138) &&
    (Nat.blt r.factor (Nat.shiftLeft 1 9792) && compare r)

variable {r : Ticket}

private theorem price_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*272))
    {i j : ℕ} (hi : i < 17) (hj : j < 17) :
    cost r i j = Wide.cost r i j := by
  have hf (x : ℕ) (f : ℕ → ℕ) : frcN x f = f x := rfl
  have hu : value r.factor i j < 2^32 :=
    code_lt (row_ok hv hi) (good_flip (row_ok hv hj)) (by decide) (by decide)
  simp only [cost,Wide.cost,hf,digit_eq hv hx hi hj]
  exact bid_eq (slot_lt _ _ _) hu

theorem income_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*272)) :
    income r = Wide.total r := by
  simp only [income,Wide.total,addUp_eq]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    price_eq hv hx (i.isLt.trans j.isLt) j.isLt

theorem diag_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*272)) :
    diag r = diagonal r.factor := by
  simp only [diag,diagonal,addUp_eq]
  exact sum_congr rfl fun i _ => digit_eq hv hx i.isLt i.isLt

theorem to_wide (h : test r = true) : Wide.test r = true := by
  obtain ⟨hg,hx,hv,hc⟩ : Nat.blt r.graph (Nat.shiftLeft 1 138) = true ∧
      Nat.blt r.factor (Nat.shiftLeft 1 9792) = true ∧ valid r.factor = true ∧
      enough (Nat.add (Nat.add 107881513663 (income r)) (Nat.shiftLeft (diag r) 14))
        (first r.factor 0) (first r.factor 1) (cross r.factor) = true := by
    simpa only [test,compare,Bool.and_eq_true] using h
  have he : r.factor < 2^(w*272) := (Nat.blt_eq.mp hx).trans_eq (Nat.one_shiftLeft _)
  rw [income_eq hv he,diag_eq hv he] at hc
  exact Bool.and_eq_true_iff.mpr ⟨hg,Bool.and_eq_true_iff.mpr ⟨hv,hc⟩⟩

theorem discard {xs : List Ticket} (hc : CAP.Enum.allList test xs = true) :
    Fast.Discards (xs.map Direct.Ticket.graph) := Wide.discard
  ((allList_iff _ _).mpr fun r hr => to_wide ((allList_iff _ _).mp hc r hr))

end T17.Rank.Direct.Row
#print axioms T17.Rank.Direct.Row.discard
