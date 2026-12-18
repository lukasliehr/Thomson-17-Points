import T17.MarkedPolar
import T17.MarkedError
import T17.OrdinaryBound

/-! Polynomial lower envelope for all marked slacks in the original Gram variables. -/
noncomputable section
namespace T17.Anchors.MarkCode
open Real T17.Anchors.Local T17.Anchors.PlainProof T17.Labels.Many

def exactP (w : Witness) (t r s : ℝ) :=
  L w t r s + (680 * τ w / 15 + Local.gain w t r s (Δ t r s)) +
    opVal w * openingAt t r s ((coul r)^3) ((coul s)^3) ((coul t)^3)

def exactQ (w : Witness) (t r s : ℝ) :=
  normalPart w t r s (Δ t r s) + normalVal w * ((coul r)^3 + (coul s)^3)

def pay (w : Witness) (h : Bool) (t r s : ℝ) :=
  ((w.charge : ℝ)/2^52 + 0.082*(t-1/4)) * ((if h then (1:ℝ) else 0) - 1/15) +
    ((w.mult:ℝ)/2^52) * ((if h then 1.422-r-s else 0) + (t+1.172-1.422)/15)

def fitP (n : Fin 11) (i j k : Band) (t r s : ℝ) :=
  let w := endpointWitness n
  active (approx n) w i j k t r s +
    (680 * τ w / 15 + (mainPart w t r s (Δ t r s) + reading (row n).low t)) +
    opVal w * openingAt t r s (slope j r) (slope k s) (slope i t) - 10*eps

def fitQ (n : Fin 11) (j k : Band) (t r s : ℝ) :=
  let w := endpointWitness n
  normalPart w t r s (Δ t r s) + normalVal w * (slope j r + slope k s)

variable {n : Fin 11} {i j k : Band} {t r s : ℝ}

structure On (n : Fin 11) (i j k : Band) (t r s : ℝ) : Prop where
  ht : t ∈ Set.Icc (left i) (right i)
  hr : r ∈ Set.Icc (left j) (right j)
  hs : s ∈ Set.Icc (left k) (right k)
  hp : (row n).lo ≤ 1000*t ∧ 1000*t ≤ (row n).hi

theorem abs_times {a b d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ d) : |a*b| ≤ d :=
  (abs_mul a b).le.trans
    ((mul_le_mul_of_nonneg_right ha (abs_nonneg b)).trans ((one_mul _).trans_le hb))

theorem On.even (h : On n i j k t r s) (ok : polarOK n = true) :
    fitP n i j k t r s + 2*eps ≤ exactP (endpointWitness n) t r s :=
  have hm := abs_times (coeff_op n) (add_three (unit_bound h.ht) (unit_bound h.hr)
    (unit_bound h.hs) (slope_err h.hr) (slope_err h.hs) (slope_err h.ht))
  have he := (abs_le.mp hm).2
  by
    have h₁ := active_le n h.ht h.hr h.hs
    have h₂ := polar_low ok h.hp
    simp only [fitP,exactP,Local.gain,slope,polarValue] at h₁ h₂ he ⊢
    have h₃ : 0 ≤ eps := by norm_num [eps]
    linear_combination h₁ + h₂ + he + 3*h₃

theorem On.odd (h : On n i j k t r s) :
    |fitQ n j k t r s - exactQ (endpointWitness n) t r s| ≤ 2*eps :=
  have hm := (abs_add_le _ _).trans (add_le_add (slope_err h.hr) (slope_err h.hs))
  have he := abs_times (coeff_normal n) hm
  by simpa only [fitQ,exactQ,slope,eps,sub_self,zero_add,← mul_sub,
      show ∀ a b c d : ℝ, a+b-(c+d) = (a-c)+(b-d) from fun _ _ _ _ => by ring, two_mul]
      using he

end T17.Anchors.MarkCode
