import T17.ScreenDomainOrder
import T17.AngleAzimuth

/-! A11. A local rule choosing the first incident ray in angular order
implies the shorter-arc condition needed by the screening theorem. -/
noncomputable section
namespace T17.Screen5

open Drawing Angle.Azimuth Real

def positive (x y : ℝ) : Prop := Same (x-y) (delta x y)

theorem delta_swap (x y : ℝ) : delta x y = delta y x :=
  congrArg arccos ((cos_neg _).symm.trans (congrArg cos (neg_sub x y)))

theorem either_dir (x y : ℝ) : positive x y ∨ positive y x :=
  (sign_delta x y).imp id fun h => by
    simpa only [positive,neg_sub,neg_neg,delta_swap y x] using h.neg

theorem between {x y z : ℝ} (h : positive x y) (g : positive x z)
    (hle : delta x z ≤ delta x y) : delta x z + delta y z = delta x y :=
  have hr : Same (y-x) (-delta x y) := by simpa only [neg_sub] using Same.neg h
  have he : cos (y-z) = cos (delta x y - delta x z) :=
    (hr.chain g).1.trans
      ((congrArg cos (show -delta x y + delta x z = -(delta x y-delta x z) by ring)).trans
        (cos_neg _))
  have h₀ : delta y z = delta x y - delta x z :=
    (congrArg arccos he).trans (arccos_cos (sub_nonneg.mpr hle)
      ((sub_le_self _ (delta_nonneg x z)).trans (delta_pi x y)))
  by linarith only [h₀]

/-- Chart and signed successor rule. If a direction is reached along the
oriented shorter arc, then the successor is on this arc and no farther.
This criterion compares the one chosen successor with each competitor. -/
def ByAngle (A : Atlas) (Y : Config) : Prop :=
  ∀ c, ∃ φ : Label → ℝ,
    (∀ i j, A.edge i c → A.edge j c → i ≠ j →
      gram Y i j = Angle.prodAt (gram Y i c) (gram Y j c) (φ i - φ j)) ∧
    ∀ i j, A.edge i c → A.edge j c → i ≠ j → positive (φ i) (φ j) →
      positive (φ i) (φ (A.turn i c)) ∧ delta (φ i) (φ (A.turn i c)) ≤ delta (φ i) (φ j)

theorem ordered_of_angle {A : Atlas} {Y : Config} (ha : A.Regular) (h : ByAngle A Y) :
    Ordered A Y :=
  fun c =>
    let ⟨φ,he,hnext⟩ := h c
    let gap := fun i j => delta (φ i) (φ j)
    have placed (i j : Label) (hi : A.edge i c) (hj : A.edge j c) (hne : i ≠ j)
        (hij : A.turn i c ≠ j) (hp : positive (φ i) (φ j)) :
        ∃ k, A.edge k c ∧ i ≠ k ∧ j ≠ k ∧ gap i k + gap j k = gap i j :=
      have h₀ := hnext i j hi hj hne hp
      ⟨A.turn i c,ha.rev (ha.post hi),(ha.back hi).symm,hij.symm,between hp h₀.1 h₀.2⟩
    ⟨gap,fun i j hi hj hne =>
      ⟨delta_nonneg _ _,delta_pi _ _, by
        simpa only [as_gram,gap] using (he i j hi hj hne).trans
          (prod_at_cos _ _ (cos_delta (φ i) (φ j)).symm)⟩,
      fun i j hi hj hne hij hji =>
        (either_dir (φ i) (φ j)).elim (placed i j hi hj hne hij) fun hdir =>
          let ⟨k,hk,hjk,hik,hg⟩ := placed j i hj hi hne.symm hji hdir
          ⟨k,hk,hik,hjk,(add_comm _ _).trans (hg.trans (delta_swap _ _))⟩⟩


open scoped Classical

/-- Advance in [0,2π), measured in the chosen orientation. -/
def advance (x y : ℝ) : ℝ := if positive x y then delta x y else 2*π-delta x y

theorem antipodal {x y : ℝ} (h : delta x y = π) : positive x y :=
  (sign_delta x y).elim id fun hn => by simpa [Same,positive,h] using hn

theorem forward_min {x y z : ℝ} (h : advance x z ≤ advance x y) (hp : positive x y) :
    positive x z ∧ delta x z ≤ delta x y :=
  have u : advance x z ≤ delta x y := h.trans_eq (if_pos hp)
  if hz : positive x z then ⟨hz,(show advance x z = delta x z from if_pos hz).ge.trans u⟩
  else
    have hlt : delta x z < π := lt_of_le_of_ne (delta_pi x z) (fun e => hz (antipodal e))
    have he : advance x z = 2*π - delta x z := if_neg hz
    False.elim ((u.trans (delta_pi x y)).not_gt (by linarith only [hlt,he]))

/-- A directly checkable local rule for a geometric successor. The condition
uses only true phase differences and comparison with the other incident rays. -/
def First (A : Atlas) (Y : Config) : Prop :=
  ∀ c, ∃ φ : Label → ℝ,
    (∀ i j, A.edge i c → A.edge j c → i ≠ j →
      gram Y i j = Angle.prodAt (gram Y i c) (gram Y j c) (φ i - φ j)) ∧
    ∀ i j, A.edge i c → A.edge j c → i ≠ j →
      advance (φ i) (φ (A.turn i c)) ≤ advance (φ i) (φ j)

theorem ordered_of_first {A : Atlas} {Y : Config} (ha : A.Regular) (h : First A Y) :
    Ordered A Y :=
  ordered_of_angle ha fun c =>
    let ⟨φ,hp,hm⟩ := h c
    ⟨φ,hp,fun i j hi hj hn => forward_min (hm i j hi hj hn)⟩

end T17.Screen5
#print axioms T17.Screen5.ordered_of_first

