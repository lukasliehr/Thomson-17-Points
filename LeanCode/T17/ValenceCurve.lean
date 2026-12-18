import T17.ValenceData

/-! Scalar bounds used by the degree inequalities. The pole-to-point
and point-to-pole force multipliers can be different. -/
noncomputable section
namespace T17.Valence
open Curves

def fits (q : Curve) : Prop := q.lo = 0 ∧ q.hi = 1734 ∧ q.prec = 48

theorem within {q : Curve} (h : fits q) {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 0.734) :
    Covers q.lo q.hi t := by
  rw [Covers,h.1,h.2.1]
  norm_num at ht ⊢
  exact ht

theorem coord {q : Curve} (h : fits q) (t : ℝ) : q.arg t = arg t := by
  rw [Curve.arg,h.1,h.2.1,arg]
  norm_num
  ring

def split_ok (p q f : dirList) : Prop :=
  p.length = 7 ∧ q.length = 7 ∧ f.length = 7 ∧
  ∀ i : Fin 7, f.getD i.val 0 = -(p.getD i.val 0 + q.getD i.val 0)

instance (p q f : dirList) : Decidable (split_ok p q f) := by
  unfold split_ok
  infer_instance

theorem series7 {p : dirList} (hp : p.length = 7) (u : ℝ) :
    seriesR p u = ∑ i : Fin 7, ((p.getD i.val 0:ℤ):ℝ)*CAP.Wsos.tV u i.val := by
  unfold seriesR
  rw [hp]

theorem split_series {p q f : dirList} (h : split_ok p q f) (x : ℝ) :
    seriesR f x = -(seriesR p x + seriesR q x) := by
  rw [series7 h.2.2.1,series7 h.1,series7 h.2.1]
  simp only [h.2.2.2, Int.cast_neg, Int.cast_add, neg_mul, add_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]

theorem linear_eq {q : Curve} (h : fits q) {p r : dirList} (he : split_ok p r q.force) (t : ℝ) :
    q.linear t = -(scaled p (arg t) + scaled r (arg t))/2 := by
  rw [Curve.linear, h.2.2, coord h, split_series he, scaled, scaled]
  ring

end T17.Valence

