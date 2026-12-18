import T17.LabelsAssembly

/-! C08. Evaluate the actual Chebyshev vectors for each of the checked
matrix blocks. The square completion holds in any frame. The two anchor
frames use the projections onto the other anchor and a common normal. -/
namespace T17.Anchors
open T17.Inner Separation Squares
open scoped RealInnerProductSpace
noncomputable section

def mode (w : Witness) (b : Block) := (w.blocks.map Block.rows).idxOf b.rows

def modeOK (w : Witness) :=
  (w.blocks.map fun b => mode w b) == List.range 13

set_option maxHeartbeats 1500000 in
theorem positions : CAP.Enum.allList modeOK witnesses = true := by decide +kernel

def direction (Y : Config) (i j : I) (n : V) (k : I) : ℂ :=
  ⟨(gram Y j k - gram Y i j * gram Y i k) / Real.sqrt (1 - gram Y i j ^ 2), ⟪n,Y k⟫⟩

def phases (Y : Config) (i j : I) (n : V) (aux : I → I → ℂ) (a k : I) :=
  if a = i then direction Y i j n k
  else if a = j then direction Y j i n k
  else aux a k

def basis (w : Witness) (Y : Config) (b : Block) (a k : I) (l : Fin b.par.n) : ℝ :=
  if a = k ∨ 13 ≤ l.val + mode w b then 0 else
    cheb ((1000 * gram Y a k + 133)/867) l.val

def extension (w : Witness) (Y : Config) (b : Block) (i j : I)
    (d : ℝ) (a : I) (column : ℕ) (l : Fin b.par.n) : ℝ :=
  if (a = i ∨ a = j) ∧ l.val + mode w b = 13 + column then
    (d * Real.sqrt (1 - gram Y i j ^ 2)) ^ mode w b
  else 0

def feature (w : Witness) (Y : Config) (i j : I) (n : V) (aux : I → I → ℂ)
    (d : ℝ) (b : Block) : BlockVectors b where
  re a k l := basis w Y b a k l * ((phases Y i j n aux a k)^mode w b).re
  im a k l := basis w Y b a k l * ((phases Y i j n aux a k)^mode w b).im
  reShift a := extension w Y b i j d a 0
  imShift a := extension w Y b i j d a 1

/-- Witness parameter d in Section 8. Its precision affects the sign
test. The affine block inequality is sound even for a different d. -/
def base (w : Witness) : ℝ :=
  ((Nat.sqrt (10^34 / (10000 - (w.endpoint.natAbs)^2)) : ℕ) : ℝ) / 10^15

def anchored {w : Witness} (hw : w ∈ witnesses) (Y : Config) (i j : I)
    (n : V) (aux : I → I → ℂ) :=
  fromWitness hw (feature w Y i j n aux (base w))

def usual (w : Witness) (Y : Config) (i j : I) :=
  baseCorrection Y i j ((w.opening:ℝ) / 2^52)

def extra (w : Witness) (Y : Config) (i j c : I) (n : V) :=
  oneCorrection Y i j c n ((w.opening:ℝ)/2^52)
    ((w.normal:ℝ)/2^52 * base w * Real.sqrt (1 - gram Y i j ^ 2))
    ((w.charge:ℝ)/2^52 + 0.082 * (gram Y i j - 1/4)) ((w.mult:ℝ)/2^52)

end
end T17.Anchors

