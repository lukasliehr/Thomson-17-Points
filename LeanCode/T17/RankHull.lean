import T17.RankChain

/-!
# A verified logarithmic-time query on all integer support slopes

Each fork stores the first integer at which its left child wins. Local
tests at the cut and its predecessor imply the ordering for the two
half-lines. Ties may go either way. The list identity links this tree
to the line segments checked by the polynomial verifier.
-/
noncomputable section
namespace T17.Rank.Curve

def score (a : Node) (z : ℤ) : ℤ := a.q + 32*z*a.k

inductive Hull where
  | tip (a : Node)
  | fork (k : ℤ) (l r : Hull)

namespace Hull

def first : Hull → Node
  | .tip a => a
  | .fork _ l _ => l.first

def last : Hull → Node
  | .tip a => a
  | .fork _ _ r => r.last

def entries : Hull → List Node
  | .tip a => [a]
  | .fork _ l r => l.entries ++ r.entries

/-- Only one child is evaluated per level. -/
def query (z : ℤ) : Hull → ℤ
  | .tip a => score a z
  | .fork k l r => if k ≤ z then l.query z else r.query z

def valid : Hull → ℤ → ℤ → Bool
  | .tip _, _, _ => true
  | .fork k l r, lo, hi =>
    decide (lo ≤ k ∧ k ≤ hi) &&
      (decide (l.last.k < r.first.k ∧ score l.last k ≤ score r.first k ∧
          score r.first (k-1) ≤ score l.last (k-1)) &&
        (l.valid k hi && r.valid lo k))

theorem boundaries {z : ℤ} : ∀ {h : Hull} {lo hi}, h.valid lo hi = true →
    (hi ≤ z → h.query z = score h.first z) ∧ (z < lo → h.query z = score h.last z)
  | .tip _,_,_,_ => ⟨fun _ => rfl,fun _ => rfl⟩
  | .fork k l r,lo,hi,h => by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨fun hz => by
      rw [query, if_pos (h.1.2.trans hz), first]
      exact (boundaries h.2.2.1).1 hz,
    fun hz => by
      rw [query, if_neg (not_le.mpr (hz.trans_le h.1.1)), last]
      exact (boundaries h.2.2.2).2 hz⟩

theorem optimal (z : ℤ) : ∀ {h : Hull} {lo hi}, h.valid lo hi = true →
    (∀ p ∈ h.entries, h.query z ≤ score p z) ∧
    h.query z ≤ score h.first z ∧ h.query z ≤ score h.last z
  | .tip _,_,_,_ => by simp [entries, query, first, last]
  | .fork k l r,lo,hi,h => by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨_,⟨h0,h1,h2⟩,hl,hr⟩ := h
    obtain ⟨fl,al,bl⟩ := optimal z hl
    obtain ⟨fr,ar,br⟩ := optimal z hr
    have order : (Hull.fork k l r).query z ≤ l.query z ∧
        (Hull.fork k l r).query z ≤ r.query z := by
      rw [query]
      split_ifs with hk
      · have hstep := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h0.le)
        have hcmp : score l.last z ≤ score r.first z := by
          unfold score at h1 ⊢
          linarith only [h1,hstep]
        exact ⟨le_rfl, (bl.trans hcmp).trans_eq ((boundaries hr).1 hk).symm⟩
      · have hstep := mul_nonneg (sub_nonneg.mpr (show z ≤ k-1 by omega)) (sub_nonneg.mpr h0.le)
        have hcmp : score r.first z ≤ score l.last z := by
          unfold score at h2 ⊢
          linarith only [h2,hstep]
        exact ⟨(ar.trans hcmp).trans_eq ((boundaries hl).2 (not_le.mp hk)).symm,le_rfl⟩
    exact ⟨fun p hp => (List.mem_append.mp hp).elim
      (fun e => order.1.trans (fl p e)) (fun e => order.2.trans (fr p e)),
      order.1.trans al, order.2.trans br⟩

def links (h : Hull) (c : Chain) : Bool :=
  (h.entries == c.first :: c.rest.map Step.next) &&
    h.valid (-(2^48)) (2^48)

theorem linked {h : Hull} {c : Chain} (hl : h.links c = true) (z : ℤ) :
    allAbove z (h.query z) c.rest c.first :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hl
  have he := eq_of_beq h1
  have hp := (optimal z h2).1
  ⟨hp c.first (by simp [he]),fun s hs => hp s.next (by rw [he]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨s,hs,rfl⟩))⟩

end Hull
end T17.Rank.Curve

