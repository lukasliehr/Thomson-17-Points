import T17.LabelsAffine

/-! The two real signal components for a marked triple. For ordered anchor
labels i,j the product t belongs to i,j, and r,s are their products
against the third vertex. Both anchor projections have normal coordinate z. -/
namespace T17.Anchors.Local
open T17.Inner Squares Separation Finset Real
open scoped RealInnerProductSpace
noncomputable section

variable {w : Witness} {Y : Config} {i j k : I}

def tail (w : Witness) (b : Block) (m : ℕ) (t : ℝ) (l : Fin b.par.n) :=
  if l.val + mode w b = 13 + m then (base w * √(1 - t^2)) ^ mode w b else 0

def axis (t r s z : ℝ) : ℂ := ⟨(s-t*r)/√(1-t^2), z⟩

def signal (w : Witness) (b : Block) (t r s z : ℝ) :=
  let p := (axis t r s z)^(mode w b)
  J b (fun l => basisAt w b r l * p.re) (tail w b 0 t) +
  J b (fun l => basisAt w b r l * p.im) (tail w b 1 t)

def trailing (w : Witness) (b : Block) (t : ℝ) :=
  pairing b (tail w b 0 t) (tail w b 0 t) + pairing b (tail w b 1 t) (tail w b 1 t)

theorem leftTail (w : Witness) (Y : Config) (b : Block) (i j : I) (m : ℕ) :
    extension w Y b i j (base w) i m = tail w b m (gram Y i j) :=
  funext fun k => by simp [extension,tail]

theorem rightTail (w : Witness) (Y : Config) (b : Block) (i j : I) (m : ℕ) :
    extension w Y b i j (base w) j m = tail w b m (gram Y i j) :=
  funext fun k => by simp [extension,tail]

theorem at_left (w : Witness) (Y : Config) (b : Block) (hik : i ≠ k)
    (j : I) (n : V) (aux : I → I → ℂ) :
    affineAt b (feature w Y i j n aux (base w) b) i k =
    signal w b (gram Y i j) (gram Y i k) (gram Y j k) ⟪n,Y k⟫ := by
  simp [affineAt,feature,signal,basisAt,basis,phases,direction,axis,hik,leftTail]

theorem at_right (w : Witness) (Y : Config) (b : Block) (hij : i ≠ j) (hjk : j ≠ k)
    (n : V) (aux : I → I → ℂ) :
    affineAt b (feature w Y i j n aux (base w) b) j k =
    signal w b (gram Y i j) (gram Y j k) (gram Y i k) ⟪n,Y k⟫ := by
  simp [affineAt,feature,signal,basisAt,basis,phases,direction,axis,hij.symm,hjk,rightTail,
    gram_symm Y j i]

theorem at_self (w : Witness) (Y : Config) (b : Block) (i j a : I)
    (n : V) (aux : I → I → ℂ) :
    affineAt b (feature w Y i j n aux (base w) b) a a = 0 := by
  simp [affineAt,feature,basis_self,J,pairing,Matrix.mulVec,dotProduct]

theorem norm_left (w : Witness) (Y : Config) (b : Block) (i j : I)
    (n : V) (aux : I → I → ℂ) :
    normAt b (feature w Y i j n aux (base w) b) i = trailing w b (gram Y i j) := by
  simp [normAt,feature,leftTail,trailing]

theorem norm_right (w : Witness) (Y : Config) (b : Block) (i j : I)
    (n : V) (aux : I → I → ℂ) :
    normAt b (feature w Y i j n aux (base w) b) j = trailing w b (gram Y i j) := by
  simp [normAt,feature,rightTail,trailing]

end
end T17.Anchors.Local

