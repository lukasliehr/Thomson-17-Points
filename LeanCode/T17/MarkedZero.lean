import T17.LabelsSecant

/-! C08. All ten zero-common endpoints have exactly vanishing odd
contribution. Check the actual off-diagonal entries linking the active
Chebyshev columns to the imaginary marker in every mode. -/
noncomputable section
namespace T17.Anchors.Local
open CAP.Enum Squares Finset T17.Separation

def realBlock (w : Witness) (b : Block) : Bool :=
  let k := mode w b
  if Nat.blt (14-k) b.par.n then
    allBelow (fun i => decide (CAP.PSD.dataEntry b.par b.rows i (14-k) = 0)) (13-k)
  else true

def realWitness (w : Witness) : Bool :=
  if w.endpoint = 25 then true else allList (realBlock w) w.blocks

set_option maxHeartbeats 6000000 in
theorem real_checked : allList realWitness witnesses = true := by decide +kernel

theorem witness_unique {u v : Witness} (hu : u ∈ witnesses) (hv : v ∈ witnesses)
    (he : u.endpoint = v.endpoint) : u = v :=
  List.inj_on_of_nodup_map (f := Witness.endpoint)
    (show (witnesses.map Witness.endpoint).Nodup by rw [inventory.1]; decide) hu hv he

variable {w : Witness} {b : Block}

theorem real_entry (hw : w ∈ witnesses) (he : w.endpoint ≠ 25) (hb : b ∈ w.blocks)
    (i j : Fin b.par.n) (hi : i.val + mode w b < 13) (hj : j.val + mode w b = 14) :
    b.matrix i j = 0 :=
  have hn : allList (realBlock w) w.blocks = true := by
    simpa only [realWitness,if_neg he] using (allList_iff _ _).mp real_checked w hw
  have ht := (allList_iff _ _).mp hn b hb
  have h₁ : j.val = 14 - mode w b := by omega
  have h₂ : 14 - mode w b < b.par.n := h₁ ▸ j.isLt
  have h₃ : i.val < 13 - mode w b := by omega
  have h₄ : allBelow (fun k => decide (CAP.PSD.dataEntry b.par b.rows k (14-mode w b) = 0))
      (13-mode w b) = true := by
    simpa only [realBlock,Nat.blt_eq,if_pos h₂] using ht
  have h₅ : CAP.PSD.dataEntry b.par b.rows i.val (14-mode w b) = 0 :=
    of_decide_eq_true ((allBelow_iff _ _).mp h₄ i.val h₃)
  have hij : i < j := by omega
  by simp [Block.matrix,CAP.PSD.gram,hij.ne,hij,h₁,h₅]

theorem matrix_symm (b : Block) (i j : Fin b.par.n) : b.matrix i j = b.matrix j i := by
  simp only [Block.matrix,Matrix.smul_apply,Matrix.map_apply,CAP.PSD.gram_symm b.par b.rows i j]

theorem pairing_symm (b : Block) (x y : Vec b) : pairing b x y = pairing b y x := by
  simp only [pairing,dotProduct,Matrix.mulVec,mul_sum]
  exact sum_comm.trans (sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
    simp only [matrix_symm b i j,mul_left_comm,mul_comm])

theorem projIm_zero (hw : w ∈ witnesses) (he : w.endpoint ≠ 25) (hb : b ∈ w.blocks)
    (t r s D : ℝ) : projIm w b t r s D = 0 := by
  have hp : pairing b (basisAt w b r) (marker w b 1) = 0 := by
    simp only [pairing,dotProduct,Matrix.mulVec,mul_sum]
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ =>
      if h : 13 ≤ i.val + mode w b then by simp [basisAt,h]
      else if h' : j.val + mode w b = 14 then
        by simp [real_entry hw he hb i j (lt_of_not_ge h) h']
      else by simp [marker,h']
  simp only [projIm,J,pairing_symm b (marker w b 1) (basisAt w b r),hp,add_zero,mul_zero]

theorem odd_zero (hw : w ∈ witnesses) (he : w.endpoint ≠ 25) (x y z : ℝ) :
    oddPart w x y z = 0 := by
  have hn (t r s D : ℝ) : normalPart w t r s D = 0 := by
    have eq := List.map_congr_left (l := w.blocks)
      (f := fun b => projIm w b t r s D + projIm w b t s r D)
      (g := fun _ => (0:ℝ))
      (fun _ hb => by simp only [projIm_zero hw he hb,add_zero])
    simp only [normalPart,eq]
    simp
  simp only [oddPart,R,hn,mul_zero]

theorem band_endpoints : ∀ b ∈ bands, b.1 ≠ 25 ∧ b.2 ≠ 25 := by decide +kernel

theorem mixed_even {p : ℤ × ℤ} (hp : p ∈ bands) (x y z : ℝ) :
    Mixed oddPart hp x y z = 0 :=
  have u := data_spec (endpoints_mem p hp).1
  have v := data_spec (endpoints_mem p hp).2
  have h := band_endpoints _ hp
  by simp only [Mixed,odd_zero u.1 (u.2.trans_ne h.1),odd_zero v.1 (v.2.trans_ne h.2),
    mul_zero,add_zero]


/-- What is left for the numerical check of the eight zero-common bands. -/
def EvenMarked : Prop :=
  ∀ p, ∀ hp : p ∈ bands, ∀ x y z, Box z x y →
    atHundred p.1 ≤ pairT z → pairT z ≤ atHundred p.2 → pairT x ≤ 33/100 →
    0 ≤ Mixed numerator hp x y z

theorem even_both (h : EvenMarked) :
    ∀ p, ∀ hp : p ∈ bands, ∀ x y z, Box z x y →
    atHundred p.1 ≤ pairT z → pairT z ≤ atHundred p.2 → pairT x ≤ 33/100 →
    Both (Mixed numerator hp x y z) (Mixed oddPart hp x y z)
      (Labels.Many.Δ (pairT z) (pairT x) (pairT y)) false :=
  fun p hp x y z hg hl hu hc =>
    have hn := h p hp x y z hg hl hu hc
    have ez := mixed_even hp x y z
    ⟨.inl ⟨hn,.inl ez.ge⟩,fun _ => .inl ⟨hn,.inl (neg_nonneg.mpr ez.le)⟩⟩

end T17.Anchors.Local
#print axioms T17.Anchors.Local.mixed_even

