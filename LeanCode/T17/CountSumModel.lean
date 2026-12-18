import T17.CountSumRadial

/-! The root columns, the 18 zonal kernels and all ordered force corrections
on a contact graph read directly from the actual Gram entries. -/
noncomputable section
namespace T17.Counts
open T17.Inner Rank

def flag (Y : Config) (i j : I) := decide (j ∈ neighbors Y i)
def tag (Y : Config) (i j : I) : Side := ⟨flag Y i j, gram Y i j⟩
def Cap (Y : Config) : Prop := ∀ i j, i ≠ j → gram Y i j ≤ 0.734

theorem flag_diag (Y : Config) (i : I) : flag Y i i = false := by simp [flag,mem_neighbors]

theorem flag_swap (Y : Config) (i j : I) : flag Y i j = flag Y j i := by
  simp only [flag,mem_neighbors,show j ≠ i ↔ i ≠ j from ne_comm,show gram Y j i = gram Y i j from real_inner_comm _ _]

theorem tag_swap (Y : Config) (i j : I) : tag Y i j = tag Y j i :=
  congrArg₂ Side.mk (flag_swap _ _ _) (real_inner_comm _ _)

variable {Y : Config} {i j k : I}

theorem tag_allowed (ha : admissible Y) (hc : Cap Y) (h : i ≠ j) :
    (tag Y i j).allowed :=
  if hm : j ∈ neighbors Y i then
    have hl : 33/100 ≤ gram Y i j := (show (33:ℝ)/100 ≤ 0.33 by norm_num).trans
      (mem_neighbors.mp hm).2
    have hu : gram Y i j ≤ 734/1000 := (hc _ _ h).trans (by norm_num)
    by simpa only [tag,flag,decide_eq_true hm,Side.allowed,if_true] using And.intro hl hu
  else
    have hu : gram Y i j ≤ 33/100 :=
      (le_of_not_ge (fun he => hm (mem_neighbors.mpr ⟨h.symm, he⟩))).trans (by norm_num)
    by simpa [tag,flag,hm,Side.allowed,gram] using And.intro (gram_lower ha i j) hu

theorem root_distance (ha : admissible Y) (i j : I) :
    Real.sqrt (2-2*(tag Y i j).t) = ‖Y i-Y j‖ :=
  have h : 2-2*(tag Y i j).t = ‖Y i-Y j‖^2 := by
    linarith only [show 1-‖Y i-Y j‖^2/2 = (tag Y i j).t from Packed.chord_inner ha i j]
  (congrArg Real.sqrt h).trans (Real.sqrt_sq (norm_nonneg _))

namespace Data
variable (D : Data)

def weights (Y : Config) (i j : I) := (D.rad (flag Y i j)).linear (gram Y i j)
def columns (Y : Config) : Roots where
  count := 13
  rank := 18
  amp := fun i m r j => if i = j then 0 else D.amp m r (tag Y i j)

def model (Y : Config) : Model where
  c := D.c / 2^49
  z := D.z
  roots := D.columns Y
  st := D.weights Y
  approx := fun i j => (D.rad (flag Y i j)).approx (gram Y i j) - (D.rad (flag Y i j)).loss

theorem weights_swap (Y : Config) (i j : I) : D.weights Y i j = D.weights Y j i := by
  rw [weights,weights, flag_swap Y i j, show gram Y i j = gram Y j i from real_inner_comm _ _]

theorem root (Y : Config) (i j k : I) (h : i ≠ j) (h' : i ≠ k) :
    (D.columns Y).S Y i j k = D.kernel (tag Y i j) (tag Y i k) (tag Y j k) := by
  simp only [Roots.S,columns,if_neg h,if_neg h',kernel,tag]
  rfl

theorem zero (Y : Config) : rootConst ((D.model Y).mixed Y) = 0 := by
  simp [rootConst, Model.mixed, model, columns, mixedForce, Roots.S]

theorem pair_eq (ha : admissible Y) (i j : I) (h : i ≠ j) :
    (D.model Y).pairPart Y i j = D.pair (tag Y i j) := by
  have diag (u v) : (D.columns Y).S Y u u v = 0 := by simp [columns, Roots.S]
  have diag' (u v) : (D.columns Y).S Y u v u = 0 := by simp [columns, Roots.S]
  have he (k) : tag Y k k = ⟨false,1⟩ := by simp [tag, flag_diag, gram, ha.2]
  simp only [Model.pairPart,model,rootPair,diag,diag',D.root Y i j j h h,
    D.root Y j i i h.symm h.symm,he,tag_swap Y j i,pair]
  simp only [tag,add_zero,two_mul]

variable {D}

structure Inputs (D : Data) (Y : Config) : Prop where
  prep : D.Prepared
  adm : admissible Y
  cap : Cap Y

theorem Inputs.pair (h : D.Inputs Y) : (D.model Y).pairClaim Y :=
  fun i j hij =>
    have he := h.prep.approx (tag_allowed h.adm h.cap hij.ne)
    have eq : (1+(1+(tag Y i j).t)*(D.rad (tag Y i j).e).linear (tag Y i j).t) *
        (Real.sqrt (2-2*(tag Y i j).t))⁻¹ =
        ‖Y i-Y j‖⁻¹ + (D.rad (tag Y i j).e).linear (tag Y i j).t *
          (1+(tag Y i j).t) * ‖Y i-Y j‖⁻¹ := by
      rw [root_distance h.adm,add_mul,one_mul,mul_comm (1+(tag Y i j).t)]
    he.trans_eq eq

end Data
end T17.Counts
