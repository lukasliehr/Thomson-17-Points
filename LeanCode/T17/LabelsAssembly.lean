import T17.LabelsAccounting
import T17.LabelsMarked
import T17.LabelsNormal

/-! The two C08 endpoint comparisons now require only the pointwise slack
tests in the ordinary and marked triples. -/
namespace T17.Anchors
open Finset Separation T17.Inner CAP.ThreePoint
open scoped RealInnerProductSpace
noncomputable section

def onMarked (f : Triple) (i j k : I) :=
  if i < j then sorted f i j k else sorted f j i k

theorem marked_sum_le {f : Triple} (h : ∀ x y z, x<y → y<z → 0 ≤ f x y z)
    {i j : I} (hij : i ≠ j) : ∑ k ∈ others i j, onMarked f i j k ≤ triples f :=
  (lt_or_gt_of_ne hij).elim
    (fun h1 => by simpa only [onMarked,h1,if_true] using extract h h1)
    (fun h2 => by simpa only [onMarked, if_neg h2.not_gt,others_swap j i] using extract h h2)

def cheb (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | n+2 => 2*t*cheb t (n+1) - cheb t n

def force (Y : Config) (w : Witness) (i j : I) :=
  ∑ n : Fin 12, ((w.force.getD n.val 0:ℤ):ℝ) / 2^52 *
    cheb ((1000 * gram Y i j + 133)/867) n.val

def slack (Y : Config) (w : Witness) (A : Squares) :=
  ordinary Y w (combined Y A (force Y w))

def marked (Y : Config) (w : Witness) (A : Squares) (i j : I) (correction : I → ℝ) (k : I) :=
  onMarked (slack Y w A) i j k + 680 * τ w / 15 + A.bonus i j k + correction k

def Nonneg (Y : Config) (w : Witness) (A : Squares) : Prop :=
  ∀ i j k, i < j → j < k → 0 ≤ slack Y w A i j k

variable {Y : Config} {i j : I} {w : Witness} {A : Squares}

theorem corrected_ledger (ha : admissible Y) (hs : stationary Y) (hij : i ≠ j)
    (hn : Nonneg Y w A) {d : I → ℝ} (hd : ∑ k ∈ others i j, d k ≤ 0) :
    680 * bound w + ∑ k ∈ others i j, marked Y w A i j d k ≤ energy Y :=
  have h1 : 680 * (bound w + τ w) + triples (slack Y w A) + sum3 A.terms ≤ energy Y := by
    simpa only [mixed_sum hs] using! ledger ha w (combined Y A (force Y w))
  have h2 := marked_sum_le (f := slack Y w A) hn hij
  have h3 := A.bonus_le hij
  by
    simp only [marked,sum_add_distrib,sum_const,others_card hij,nsmul_eq_mul,Nat.cast_ofNat]
    linarith only [hd,h1,h2,h3]

/-- The remaining 665 terms were already discarded using their pointwise
nonnegativity. Each stored value here is their lower bound of zero. -/
def assemble (ha : admissible Y) (hs : stationary Y) (hij : i ≠ j)
    (hn : Nonneg Y w A) {d : I → ℝ} (hd : ∑ k ∈ others i j, d k ≤ 0) :
    Account Y i j w where
  ordinary := fun _ => 0
  marked := marked Y w A i j d
  lower := by simpa only [sum_const_zero,add_zero] using corrected_ledger ha hs hij hn hd
  nonneg := fun _ => le_rfl

end
end T17.Anchors

