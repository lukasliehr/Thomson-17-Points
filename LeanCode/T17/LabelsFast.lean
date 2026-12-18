import T17.LabelsActive

/-! Keep the lower Kronecker coordinate inside each matrix multiplication
and use symmetry to share each harmonic component across both orders. -/
namespace T17.Anchors.PlainProof
open T17.Anchors.Local T17.Anchors.Squares
open T17.Rank (Fraction)
open T17.Rank.Fraction Finset
noncomputable section
namespace F

theorem q_swap (r s t : ℝ) : ∀ m : ℕ, Inner.Q m r s t = Inner.Q m s r t
  | 0 => by simp [Inner.Q,CAP.ThreePoint.QZ]
  | 1 => by simp [Inner.Q,CAP.ThreePoint.QZ,mul_comm]
  | m+2 => by
    rw [Qstep,Qstep,q_swap r s t (m+1),q_swap r s t m,mul_comm r s,
      mul_comm (1-r*r) (1-s*s)]

theorem matrix_swap (b : Block) (i j : Fin b.par.n) : b.matrix i j = b.matrix j i := by
  simp only [Block.matrix,Matrix.smul_apply,Matrix.map_apply,
    CAP.PSD.gram_symm b.par b.rows i j]

theorem pairing_swap (b : Block) (x y : Vec b) :
    pairing b x y = pairing b y x := by
  simp only [pairing,dotProduct,Matrix.mulVec,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [matrix_swap b i j]
    ring

theorem root_swap (w : Witness) (r s t : ℝ) :
    root w r s t = root w s r t :=
  congrArg List.sum (List.map_congr_left fun _ _ =>
    congrArg₂ (· * ·) (q_swap r s t _) (pairing_swap _ _ _))

def couple (f : Approximant) (w : Witness) (i j : Band) (r s t : Fraction) :=
  2 * roots w s r t +
   (mult w r * read (f.slope j) s + mult w s * read (f.slope i) r) * (t-r*s)

theorem couple_val (x y z : ℝ) (f : Approximant) (w : Witness) (i j : Band) (r s t : Fraction) :
    val x y z (couple f w i j r s t) =
      adjusted f w j (val x y z r) (val x y z s) (val x y z t) +
      adjusted f w i (val x y z s) (val x y z r) (val x y z t) := by
  simp only [couple,adjusted,roots_val,mult_val,read_val,add_val,mul_val,two_val,sub_val,
    root_swap w (val x y z r) (val x y z s)]
  ring

def fast (f : Approximant) (w : Witness) (i j k : Band) :=
  let u := band i 0
  let v := band j 1
  let t := band k 2
  read (f.lower i) u + read (f.lower j) v + read (f.lower k) t -
    (couple f w i j u v t + couple f w i k u t v + couple f w j k v t u) -
    debit w - (lit 2).divBy (10^10)

theorem fast_val (x y z : ℝ) (f : Approximant) (w : Witness) (i j k : Band) :
    val x y z (fast f w i j k) = active f w i j k (axis i x) (axis j y) (axis k z) := by
  simp only [fast,active,add_val,sub_val,read_val,couple_val,debit_val,band_val,
    divBy_val _ _ _ _ (by decide : 0 < 10^10),lit_val,Nat.cast_pow,Nat.cast_ofNat,Int.cast_ofNat,
    show ![x,y,z] 0 = x from rfl,show ![x,y,z] 1 = y from rfl,show ![x,y,z] 2 = z from rfl]
  ring

end F
end
end T17.Anchors.PlainProof

