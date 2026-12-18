import T17.LabelsFixed

/-! Express each ordinary C08 inequality as a function of three real
Gram entries, independent of the labels and the other fourteen points. -/
namespace T17.Anchors.Local
open T17.Inner Squares Separation
noncomputable section

def basisAt (w : Witness) (b : Block) (t : ℝ) (l : Fin b.par.n) :=
  if 13 ≤ l.val + mode w b then 0 else cheb ((1000 * t + 133)/867) l.val

def multiplier (w : Witness) (t : ℝ) :=
  ∑ n : Fin 12, ((w.force.getD n.val 0:ℤ):ℝ) / 2^52 *
    cheb ((1000 * t + 133)/867) n.val

def root (w : Witness) (r s t : ℝ) : ℝ :=
  (w.blocks.map fun b => Q (mode w b) r s t * pairing b (basisAt w b r) (basisAt w b s)).sum

def term (w : Witness) (r s t : ℝ) : ℝ :=
  root w r s t + multiplier w r * ((coul s)^3 * (t-r*s))

def pairTerm (w : Witness) (r : ℝ) :=
  coul r - (term w r r 1 + term w r r 1) - 2 * Rank.Zonal.total (weights w) r

def L (w : Witness) (r s t : ℝ) :=
  pairTerm w r / 15 + pairTerm w s / 15 + pairTerm w t / 15 -
    (term w r s t + term w s r t + term w r t s + term w t r s +
     term w s t r + term w t s r) -
    (bound w + τ w + 17 * Rank.Zonal.mass (weights w) / 680)

def T (Y : Config) (w : Witness) := rootForm w Y + Rank.mixedForce Y (force Y w)

variable {Y : Config} {i j k : I} {w : Witness}

theorem basis_eq (w : Witness) (Y : Config) (b : Block) (h : i ≠ j) :
    basis w Y b i j = basisAt w b (gram Y i j) :=
  funext fun l => by simp only [basis,basisAt,h,false_or]

theorem basis_self (w : Witness) (Y : Config) (b : Block) (i : I) :
    basis w Y b i i = 0 :=
  funext fun _ => by simp [basis]

theorem cross_eq (ha : admissible Y) (w : Witness) (hij : i ≠ j) (hik : i ≠ k) :
    T Y w i j k = term w (gram Y i j) (gram Y i k) (gram Y j k) := by
  simp only [T,Pi.add_apply,rootForm,rootAt,Rank.mixed_eq Y _ hij,term,root,
    basis_eq _ _ _ hij,basis_eq _ _ _ hik,inv_coul ha,force,multiplier]

theorem first (w : Witness) (Y : Config) (i j : I) : T Y w i i j = 0 :=
  have hz : rootForm w Y i i j = 0 := by
    simp [rootForm,rootAt,basis_self,pairing]
  by simp [T,hz,Rank.mixedForce]

theorem second (w : Witness) (Y : Config) (i j : I) : T Y w i j i = 0 :=
  have hz : rootForm w Y i j i = 0 := by
    simp [rootForm,rootAt,basis_self,pairing]
  by simp [T,hz,Rank.self_force]

theorem diagonal (w : Witness) (Y : Config) : rootConst (T Y w) = 0 := by
  simp only [rootConst, first, Finset.sum_const_zero]

theorem radial_eq (ha : admissible Y) (w : Witness) (hij : i ≠ j) :
    Anchors.radial Y w (T Y w) i j = pairTerm w (gram Y i j) := by
  rw [Anchors.radial,rootPair,first,second,first,second,cross_eq ha w hij hij,
    cross_eq ha w hij.symm hij.symm, gram_one ha i, gram_one ha j,gram_symm Y j i,
    pairTerm, inv_coul ha]
  simp only [add_zero]

theorem eval (ha : admissible Y) (w : Witness)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ordinary Y w (T Y w) i j k = L w (gram Y i j) (gram Y i k) (gram Y j k) := by
  rw [ordinary,shares,radial_eq ha w hij,radial_eq ha w hik,radial_eq ha w hjk,
    rootMixed, cross_eq ha w hij hik, cross_eq ha w hik hij, cross_eq ha w hij.symm hjk,
    cross_eq ha w hjk hij.symm, cross_eq ha w hik.symm hjk.symm, cross_eq ha w hjk.symm hik.symm,
    gram_symm Y j i,gram_symm Y k i,gram_symm Y k j,debit,diagonal,zero_add,L]

def region (r s t : ℝ) : Prop :=
  r ∈ Set.Icc (-1:ℝ) 0.734 ∧ s ∈ Set.Icc (-1:ℝ) 0.734 ∧
  t ∈ Set.Icc (-1:ℝ) 0.734 ∧ 0 ≤ 1-r^2-s^2-t^2+2*r*s*t

def Test : Prop := ∀ w ∈ witnesses, ∀ r s t, region r s t → 0 ≤ L w r s t

theorem region_of_config (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ U)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    region (gram Y i j) (gram Y i k) (gram Y j k) :=
  have hh := C03_cap ha hs (Labels.Gap.ceiling hu)
  ⟨⟨gram_neg_one ha i j,hh i j hij⟩,⟨gram_neg_one ha i k,hh i k hik⟩,
   ⟨gram_neg_one ha j k,hh j k hjk⟩,gram_det_nonneg (ha.2 i) (ha.2 j) (ha.2 k)⟩

theorem ordinary_check (h : Test) (ha : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ U) : OrdinaryCheck Y :=
  fun w hw _ _ _ hij hjk =>
    (h w hw _ _ _ (region_of_config ha hs hu hij.ne (hij.trans hjk).ne hjk.ne)).trans_eq
      (eval ha w hij.ne (hij.trans hjk).ne hjk.ne).symm

theorem swap12 (w : Witness) (r s t : ℝ) : L w s r t = L w r s t := by
  unfold L
  ring

theorem swap23 (w : Witness) (r s t : ℝ) : L w r t s = L w r s t := by
  unfold L
  ring

theorem sorted_eq (ha : admissible Y) (w : Witness)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    sorted (ordinary Y w (T Y w)) i j k = L w (gram Y i j) (gram Y i k) (gram Y j k) :=
  if h : k < i then by
    rw [sorted, if_pos h, eval ha w hik.symm hjk.symm hij,
      gram_symm Y k i,gram_symm Y k j,swap23,swap12]
  else if g : k < j then by
    rw [sorted, if_neg h, if_pos g, eval ha w hik hij hjk.symm,gram_symm Y k j,swap12]
  else by rw [sorted,if_neg h,if_neg g,eval ha w hij hik hjk]

theorem marked_eq (ha : admissible Y) (w : Witness)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    onMarked (ordinary Y w (T Y w)) i j k = L w (gram Y i j) (gram Y i k) (gram Y j k) :=
  if h : i < j then by rw [onMarked,if_pos h,sorted_eq ha w hij hik hjk]
  else by rw [onMarked,if_neg h,sorted_eq ha w hij.symm hjk hik,gram_symm Y j i,swap23]

end
end T17.Anchors.Local

