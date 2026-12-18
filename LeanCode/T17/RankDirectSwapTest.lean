import T17.RankDirectMirror

/-! Constant-depth sign-reversed Gram verification. -/
noncomputable section
namespace T17.Rank.Direct.Swaps
open CAP CAP.PSD CAP.Enum Fast Finset
set_option exponentiation.threshold 10240
def read (r : Ticket) (i j : ℕ) :=
  Nat.land (Nat.shiftRight (spread r.factor j) (Nat.mul 576 i)) 4294967295
def cost (r : Ticket) (i j : ℕ) :=
  frcN (Inner.kind r.graph i j) fun t =>
    Inner.offer (read r i j) (Nat.land (Nat.shiftRight (Jump.select t)
      (Nat.mul 144 (Inner.index r.hint i j))) (mask 144))
def total (r : Ticket) := addUp (fun j => addUp (fun i => cost r i j) j) 17
def diag (r : Ticket) := addUp (fun i => slot Row.stride (spread r.factor i) i) 17
def test (r : Ticket) :=
  let p := Nat.add (Nat.add 107881513663 (total r)) (Nat.shiftLeft (diag r) 14)
  Nat.blt r.graph (Nat.shiftLeft 1 138) && (Nat.blt r.factor (Nat.shiftLeft 1 9792) &&
    (valid r.factor && enough p (first r.factor 0) (first r.factor 1) (cross r.factor)))

variable {r : Ticket}

theorem cost_eq (hv : valid r.factor = true) (i j : ℕ) (hj : j < 17) :
    cost r i j = Inner.cost r i j := by
  have e : read r i j = Inner.read r i j := by
    rw [read,Inner.read,spread_eq hv hj]
  simp only [cost,Inner.cost,e]

theorem total_eq (hv : valid r.factor = true) : total r = Inner.income r := by
  simp only [total,Inner.income,addUp_eq]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => cost_eq hv i j j.isLt

theorem diag_eq (hv : valid r.factor = true) : diag r = Row.diag r := by
  simp only [diag,Row.diag,addUp_eq]
  exact sum_congr rfl fun i _ => congrArg (fun x => slot Row.stride x i.val) (spread_eq hv i.isLt)

theorem to_inner (h : test r = true) : Inner.test r = true := by
  simp only [test,Bool.and_eq_true] at h
  have hv := h.2.2.1
  rw [total_eq hv,diag_eq hv] at h
  simpa only [Inner.test,Bool.and_eq_true] using h

theorem discard {xs : List Ticket} (hc : CAP.Enum.allList test xs = true) :
    Fast.Discards (xs.map Direct.Ticket.graph) := Inner.discard
  ((allList_iff _ _).mpr fun r hr => to_inner ((allList_iff _ _).mp hc r hr))

end T17.Rank.Direct.Swaps
#print axioms T17.Rank.Direct.Swaps.discard
