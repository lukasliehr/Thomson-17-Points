import T17.RankDirectGather

/-! C10 with direct incidence masks and a triangular sum. -/
noncomputable section
namespace T17.Rank.Direct.Wide
open Fast CAP CAP.PSD Labels CAP.Enum Finset
abbrev Ticket := Direct.Ticket

def cost (r : Ticket) (i j : ℕ) :=
  frcN (classify r.graph i j) fun t =>
  frcN (value r.factor i j) fun s =>
    Jump.value s (slot 144 (Jump.select t) (slot 9 r.hint (Nat.add (Nat.mul 17 i) j)))
def total (r : Ticket) := addUp (fun j => addUp (fun i => cost r i j) j) 17
def assess (r : Ticket) :=
  let p := Nat.add (Nat.add 107881513663 (total r)) (Nat.shiftLeft (diagonal r.factor) 14)
  valid r.factor && enough p (first r.factor 0) (first r.factor 1) (cross r.factor)

def test (r : Ticket) := Nat.blt r.graph (Nat.shiftLeft 1 138) && assess r

private theorem restrict (f : Label → ℕ) (j : Label) :
    (∑ k : Fin j.val, f (Fin.castLE j.isLt.le k)) =
      ∑ i : Label, if i < j then f i else 0 := by
  rw [← sum_filter]
  exact sum_bij (fun i _ => Fin.castLE j.isLt.le i)
    (fun i _ => mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
    (fun i _ k _ h => Fin.ext (congrArg (fun a : Fin 17 => a.val) h))
    (fun i hi => ⟨⟨i.val, (mem_filter.mp hi).2⟩,mem_univ _,rfl⟩)
    (fun _ _ => rfl)

theorem cost_eq {r : Ticket} (h : r.graph < 2^138) (i j : Label) (hij : i < j) :
    cost r i j = price r i j := by
  have hi : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hj : vertex j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [cost,price,hi,hj,classify_eq h i j hij]

theorem total_eq {r : Ticket} (h : r.graph < 2^138) : total r = prices r := by
  simp only [total,prices,addUp_eq]
  refine sum_congr rfl fun j _ => ?_
  have e (i : Label) :
      Bool.rec (motive := fun _ => ℕ) 0 (price r i j) (Nat.blt i.val j.val) =
        if i < j then price r i j else 0 := by
    by_cases hh : i < j
    · rw [if_pos hh,Nat.blt_eq.mpr hh]
    · rw [if_neg hh,show Nat.blt i.val j.val = false from
        Bool.eq_false_iff.mpr (fun a => hh (Nat.blt_eq.mp a))]
  simp only [e,← restrict (fun i => price r i j) j]
  exact sum_congr rfl fun i _ => cost_eq h (Fin.castLE j.isLt.le i) j i.isLt

theorem to_direct {r : Ticket} (hc : test r = true) : Direct.test r = true := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
  unfold assess at hb
  rw [total_eq ((Nat.blt_eq.mp ha).trans_eq (Nat.one_shiftLeft _))] at hb
  exact hb

theorem discard {xs : List Ticket} (hc : CAP.Enum.allList test xs = true) :
    Fast.Discards (xs.map Direct.Ticket.graph) := Direct.discard
  ((allList_iff _ _).mpr fun r hr => to_direct ((allList_iff _ _).mp hc r hr))

end T17.Rank.Direct.Wide
#print axioms T17.Rank.Direct.Wide.discard
