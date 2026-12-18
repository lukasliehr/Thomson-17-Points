import T17.FactorArithmetic
import T17.FactorData
import CAP.Enum.ListSound

/-! The 51-coordinate block formula in Section 3. The computational and
real interpretations come from the same verified interval expressions. -/

noncomputable section
namespace T17.Factor

def cosK (k : ℕ) : Expr :=
  let c := (root (const 5) - const 1) * (const 4)⁻¹
  let d := c + (const 2)⁻¹
  if k == 0 then const 1
  else if k == 1 || k == 9 then d
  else if k == 2 || k == 8 then c
  else if k == 3 || k == 7 then const 0 - c
  else if k == 4 || k == 6 then const 0 - d
  else const 0 - const 1

def sinK (k : ℕ) : Expr :=
  let s := root (const 1 - cosK k * cosK k)
  if k == 0 || k == 5 then const 0 else if k < 5 then s else const 0 - s

def ringCoord (z : Expr) (k a : ℕ) : Expr :=
  let r := root (const 1 - z*z)
  if a == 0 then r * cosK k else if a == 1 then r * sinK k else z

def coord (i a : ℕ) : Expr :=
  if i == 0 then (if a == 2 then const 1 else const 0)
  else if i == 1 then (if a == 2 then const 0 - const 1 else const 0)
  else if i < 7 then ringCoord height (2*(i-2)) a
  else if i < 12 then ringCoord (const 0 - height) (2*(i-7)) a
  else ringCoord (const 0) (2*(i-12)+1) a

def innerE (i j : ℕ) : Expr := total 3 (fun a => coord i a * coord j a)
def sqChord (i j : ℕ) : Expr := const 2 - const 2 * innerE i j
def cubeInv (i j : ℕ) : Expr := (root (sqChord i j))⁻¹ * (sqChord i j)⁻¹
def fifthInv (i j : ℕ) : Expr := cubeInv i j * (sqChord i j)⁻¹

/-- Coefficient of coordinate a of d_i in component k of x_i × d_i. -/
def cross (i a k : ℕ) : Expr :=
  if k == (a+1)%3 then coord i ((a+2)%3)
  else if k == (a+2)%3 then const 0 - coord i ((a+1)%3) else const 0

def delta (a b : ℕ) : Expr := if a == b then const 1 else const 0
def cA : Expr := const 14765 * (const 10000)⁻¹
def gap : Expr := const 115 * (const 10000)⁻¹

/-- Same-site blocks sum the diagonal blocks of all 16 incident pairs.
Cross-site blocks receive just the contribution of their own pair. -/
def blockA (i j a b : ℕ) : Expr :=
  if i == j then
    total 17 fun l => if i == l then const 0 else
      cA * fifthInv i l * coord l a * coord l b -
      cubeInv i l * innerE i l * (const 2)⁻¹ * delta a b
  else
    cA * fifthInv i j * coord j a * coord i b + cubeInv i j * (const 2)⁻¹ * delta a b

def entry (r s : ℕ) : Expr :=
  let i := r / 3
  let j := s / 3
  let a := r % 3
  let b := s % 3
  blockA i j a b - gap * delta r s +
    (if i == j then const 600 * coord i a * coord i b else const 0) +
    const 10 * total 3 (fun k => cross i a k * cross j b k)

/-- The symmetric matrix specified by its upper triangle. -/
def symEntry (r s : ℕ) : Expr :=
  if r < s then entry r s else entry s r

def localMatrix (h : ℝ) : Matrix (Fin 51) (Fin 51) ℝ :=
  fun r s => (symEntry r s).val h

def data (r s : ℕ) : Expr :=
  const (CAP.triEnt par.w par.n rows r (s-r)) - const (2^(par.a-1))

def gramE (r s : ℕ) : Expr :=
  if r == s then const 2 * data r r else if r < s then data r s else data s r

def residual (r s : ℕ) : Expr := const (10^12) * symEntry r s - gramE r s

def margin (n : ℕ) (x : ℕ → ℕ → Expr) (r : ℕ) : Expr :=
  x r r - total n (fun s => if s == r then const 0 else mag (x r s))

def checkRow (r : ℕ) : Bool := positive (margin 51 residual r)

/-- The frame XᵀX minus the uniform lower bound. -/
def frameE (a b : ℕ) : Expr :=
  total 17 (fun i => coord i a * coord i b) - const 564 * (const 100)⁻¹ * delta a b

def pairCheck (i j : ℕ) : Bool :=
  (i == j) || (positive (const 1000 * sqChord i j - const 716) &&
    positive (const 23 - const 10 * fifthInv i j))

end T17.Factor

