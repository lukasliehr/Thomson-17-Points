import T17.CountSumWitness
import T17.CountSumTotals
import T17.CountSumForce

/-! C06. Combine the two polynomial tests with exact incidence multiplicities.
No numerical histogram or graph-encoding assumption is needed. -/
noncomputable section
namespace T17.Counts
open T17.Inner T17.Drawing Curves

theorem preparedH : dataH.Prepared where
  count := rfl
  rad
    | false => ⟨⟨rfl,rfl⟩, hRadial0Row0, hRadial0_ok⟩
    | true => ⟨⟨rfl,rfl⟩, hRadial1Row0, hRadial1_ok⟩
  inv
    | false => ⟨⟨rfl,rfl⟩, hInverse0Row0, hInverse0Row1, hInverse0_ok⟩
    | true => ⟨⟨rfl,rfl⟩, hInverse1Row0, hInverse1Row1, hInverse1_ok⟩

theorem preparedV : dataV.Prepared where
  count := rfl
  rad
    | false => ⟨⟨rfl,rfl⟩, vRadial0Row0, vRadial0_ok⟩
    | true => ⟨⟨rfl,rfl⟩, vRadial1Row0, vRadial1_ok⟩
  inv
    | false => ⟨⟨rfl,rfl⟩, vInverse0Row0, vInverse0Row1, vInverse0_ok⟩
    | true => ⟨⟨rfl,rfl⟩, vInverse1Row0, vInverse1Row1, vInverse1_ok⟩

variable {Y : Config} {m T W : ℝ}

theorem Data.bonus_eq (D : Data) :
    D.bonus Y = (fun i j k => lift3 Y D.affine i j k + lift3 Y D.fee i j k -
        shares (D.charge Y) i j k) :=
  funext fun i => funext fun j => funext fun k => by
    simp only [Data.bonus,Data.credit,lift3,Data.fee,shares,Data.charge,
      tag_swap Y k j,tag_swap Y j i,tag_swap Y k i]

theorem Data.resum {D : Data} (hp : D.Prepared) (hc : D.Checked)
    (ha : admissible Y) (hs : stationary Y) (hu : Cap Y) (hd : Degrees Y)
    (hl : Rank.commonLimit Y) (h : Multiplicity Y m T W) : D.result (energy Y) m T W :=
  have hag := Data.Inputs.aggregate (D := D) ⟨hp,ha,hu⟩ hs hc
  have ht := D.tax_nonneg Y hd hl
  by
    rw [D.bonus_eq, triple_sub,triples_add,D.affine_total h,D.fee_total h] at hag
    exact show 680 * D.c / 2^49 - 17 * ((D.Z.map fun n => n^2).sum : ℕ) / (2^49 : ℝ)^2 -
        ((680 - 15*m + W - T)*D.l₀ + (15*m - 2*W + 3*T)*D.l₁ +
          (W - 3*T)*D.l₂ + T*D.l₃) / 10^9 ≤
        energy Y + (D.a*m + D.b*T + D.g*W + D.d) / 2^49 by linarith only [hag,ht]

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
  {M : Map E F}

theorem multiplicities (h : Contacts Y M) (hd : Degrees Y) (K : Fan M) (fac : Facial Y M) :
    Multiplicity Y (stats h hd K).edges (stats h hd K).triangles (wedges Y) :=
  ⟨edge_total Y _ (stats h hd K).twice, wedge_total hd, triangle_total h hd fac⟩

theorem countTests (ha : admissible Y) (hs : stationary Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (h : Contacts Y M) (hd : Degrees Y) (K : Fan M) (fac : Facial Y M)
    (hH : dataH.Checked) (hV : dataV.Checked) : CountTests (stats h hd K) :=
  let hl := faces_limit h fac
  let hm := multiplicities h hd K fac
  ⟨Data.resum preparedH hH ha hs hc hd hl hm,Data.resum preparedV hV ha hs hc hd hl hm⟩

end T17.Counts
#print axioms T17.Counts.countTests
