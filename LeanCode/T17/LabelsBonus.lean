import T17.LabelsSignal

namespace T17.Anchors.Local
open T17.Inner Squares Separation Finset Real
open scoped RealInnerProductSpace
noncomputable section

variable {w : Witness} {Y : Config} {i j k : I} {n : V} {aux : I → I → ℂ}

def joint (w : Witness) (t r s z : ℝ) :=
  (w.blocks.map fun b => signal w b t r s z + signal w b t s r z).sum

def along (w : Witness) (t : ℝ) :=
  (w.blocks.map fun b => signal w b t t 1 0).sum

def trace (w : Witness) (t : ℝ) :=
  (w.blocks.map fun b => trailing w b t + trailing w b t).sum

def boost (w : Witness) (t r s z : ℝ) :=
  joint w t r s z + (along w t + along w t - trace w t)/15

theorem linear (hw : w ∈ witnesses) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (anchored hw Y i j n aux).linear k =
    joint w (gram Y i j) (gram Y i k) (gram Y j k) ⟪n,Y k⟫ :=
  (all_affine hw _ _).trans (congrArg List.sum
    (List.map_congr_left fun b _ =>
      (affine_pair w Y b hij n aux _ k).trans (congrArg₂ (· + ·)
        (at_left w Y b hik j n aux) (at_right w Y b hij hjk n aux))))

theorem linear_i (ha : admissible Y) (hw : w ∈ witnesses) (hij : i ≠ j) (hi : ⟪n,Y i⟫ = 0) :
    (anchored hw Y i j n aux).linear i = along w (gram Y i j) :=
  (all_affine hw _ _).trans (congrArg List.sum
    (List.map_congr_left fun b _ =>
      (affine_pair w Y b hij n aux _ i).trans (by
        rw [at_self, zero_add, at_right w Y b hij hij.symm,gram_symm Y j i,gram_one ha,hi])))

theorem linear_j (ha : admissible Y) (hw : w ∈ witnesses) (hij : i ≠ j) (hj : ⟪n,Y j⟫ = 0) :
    (anchored hw Y i j n aux).linear j = along w (gram Y i j) :=
  (all_affine hw _ _).trans (congrArg List.sum
    (List.map_congr_left fun b _ =>
      (affine_pair w Y b hij n aux _ j).trans (by
        rw [at_self, add_zero, at_left w Y b hij,gram_one ha,hj])))

theorem cost (hw : w ∈ witnesses) (hij : i ≠ j) :
    (anchored hw Y i j n aux).cost = trace w (gram Y i j) :=
  (all_cost hw _).trans (congrArg List.sum
    (List.map_congr_left fun b _ =>
      (cost_pair w Y b hij n aux _).trans (congrArg₂ (· + ·)
        (norm_left w Y b i j n aux) (norm_right w Y b i j n aux))))

theorem bonus_eq (ha : admissible Y) (hw : w ∈ witnesses)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : ⟪n,Y i⟫ = 0) (hj : ⟪n,Y j⟫ = 0) :
    (anchored hw Y i j n aux).bonus i j k =
      boost w (gram Y i j) (gram Y i k) (gram Y j k) ⟪n,Y k⟫ := by
  rw [bonus, linear hw hij hik hjk, linear_i ha hw hij hi, linear_j ha hw hij hj,
    cost hw hij, boost]

end
end T17.Anchors.Local

