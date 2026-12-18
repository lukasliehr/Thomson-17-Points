import T17.RankCharge
import T17.RankForce
import T17.RankDomains
import T17.RankHistogram

/-!
# Section 10, deriving the histogram inequality

A common triple lower bound, the radial lower estimate, and the normalized
positive components suffice. This combines the incidence identity, all
eighteen zonal forms, the rooted forms, and the zero stationary force.
-/
noncomputable section
namespace T17.Rank
open Finset T17.Inner

theorem share_const (f : Products) {i j : Label} (h : i ≠ j) :
    shareSum (fun i j _ => f i j / 15) i j = f i j :=
  have ht := incidence 0 h (fun _ => f i j / 15)
  ht.trans (by ring)

theorem triple_const (c : ℝ) : triples (fun _ _ _ => c) = 680*c :=
  let s : Triple := fun _ _ _ => c / 3
  have he : shares s = fun _ _ _ => c :=
    funext fun i => funext fun j => funext fun k => by simp [s, shares]; ring
  have hp : pairs (shareSum s) = pairs (fun _ _ => 5*c) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      if h : i < j then
        have hq : shareSum s i j = 5*c :=
          (incidence 0 h.ne (fun _ => c/3)).trans (by ring)
        by simpa only [if_pos h] using hq
      else by simp [h]
  have ht : (∑ _ : Label, ∑ _ : Label, 5*c) =
      (∑ _ : Label, 5*c) + 2*pairs (fun _ _ => 5*c) :=
    Packed.split_sum (fun _ _ => 5*c) (fun _ _ => rfl)
  by
    rw [← he, ← share_identity, hp]
    norm_num [Label] at ht
    linarith only [ht]

structure Model where
  c : ℝ
  z : Zonal.Weights
  roots : Roots
  st : Products
  approx : Products

namespace Model

variable (m : Model) (Y : Config)

def mixed : Triple := m.roots.S Y - mixedForce Y m.st
def pairPart (i j : Label) : ℝ :=
  m.approx i j - rootPair (m.roots.S Y) i j - 2 * Zonal.total m.z (gram Y i j)

def pairClaim : Prop :=
  ∀ i j, i < j →
    m.approx i j ≤ ‖Y i - Y j‖⁻¹ + m.st i j * (1 + gram Y i j) * ‖Y i - Y j‖⁻¹

def tripleClaim (s : Shares) (q : ℕ) : Prop :=
  ∀ i j k, i < j → j < k →
    m.c + rootMixed (m.mixed Y) i j k ≤
      shares (fun u v _ => m.pairPart Y u v / 15) i j k + shares (s.bonus q Y) i j k

def margin (s : Shares) : Prop :=
  U + ((s.base : ℝ) + 136 * Shares.loss) / 2^49 < 680 * m.c - 17 * Zonal.mass m.z

theorem pair_eq (i j : Label) :
    rootPair (m.mixed Y) i j =
      rootPair (m.roots.S Y) i j - rootPair (mixedForce Y m.st) i j := by
  simp only [mixed, rootPair, Pi.sub_apply]
  ring

theorem pair_bound (ha : admissible Y) (hs : ∀ i j, m.st i j = m.st j i)
    (hp : m.pairClaim Y) (i j : Label) (h : i < j) :
    shareSum (fun u v _ => m.pairPart Y u v / 15) i j + rootPair (m.mixed Y) i j +
      2 * Zonal.total m.z (gram Y i j) ≤ ‖Y i - Y j‖⁻¹ + 0 + 0 := by
  rw [share_const _ h.ne, pair_eq, force_diagonal ha hs h.ne, pairPart]
  linarith only [hp i j h]

theorem histogram {s : Shares} {q : ℕ} (hc : ValidCounts q)
    (ha : admissible Y) (hy : stationary Y) (hs : ∀ i j, m.st i j = m.st j i)
    (h0 : rootConst (m.mixed Y) = 0) (hp : m.pairClaim Y)
    (ht : m.tripleClaim Y s q) (hm : m.margin s) :
    s.histogram Y (pairType q) :=
  have h := account (Y := Y) (fun u v _ => m.pairPart Y u v / 15)
    (rootMixed (m.mixed Y)) (fun _ _ _ => m.c) (shares (s.bonus q Y))
    (rootPair (m.mixed Y)) (fun i j => 2 * Zonal.total m.z (gram Y i j))
    (fun _ _ => 0) (fun _ _ => 0) (rootConst (m.mixed Y)) (17 * Zonal.mass m.z)
    (corrected_pos ha hy m.roots m.st) (Zonal.charge m.z ha) (m.pair_bound Y ha hs hp) ht
  by
    rw [Shares.histogram, s.credits Y hc]
    rw [triple_const, h0, show pairs (fun _ _ => 0) = 0 by simp [pairs]] at h
    unfold margin at hm
    linarith only [h,hm]

end Model
end T17.Rank

