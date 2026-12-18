import T17.RankDirect
import T17.RankJumpTest

/-!
# Small integer rank witnesses
The 16 columns are a positive pair followed by 14 subtracted Gram
columns. Entries use 2^-12 units, so all resulting slopes are already
on the 2^-24 grid of the shared curves.
-/
noncomputable section
namespace T17.Rank.Direct
open CAP CAP.PSD Fast Labels

structure Ticket where
  graph : ℕ
  factor : ℕ
  hint : ℕ

def w : ℕ := 36
def c : ℕ := 8192
def u (x : ℕ) (i : ℕ) := slot 576 x i

def valid (x : ℕ) := CAP.Enum.allBelow (fun i => colOk w 16 14 (u x i)) 17

def flip (y : ℕ) :=
  let lo := Nat.land y (mask 72)
  let hi := Nat.sub (Nat.mul 16384 (ones w 14)) (Nat.shiftRight y 72)
  Nat.add lo (Nat.shiftLeft hi 72)

def code (n x y : ℕ) :=
  let d := dotP w n x (revP w y n)
  let a := dotP w n x (ones w n)
  let b := dotP w n y (ones w n)
  Nat.sub (Nat.add d (Nat.add Bin.biasZ (Nat.mul n (Nat.mul c c)))) (Nat.mul c (Nat.add a b))

def value (x i j : ℕ) := code 16 (u x i) (flip (u x j))

def colWord (x k : ℕ) :=
  addUp (fun i => Nat.shiftLeft (slot w (u x i) k) (Nat.mul w i)) 17

def first (x k : ℕ) := Nat.sub (code 17 (colWord x k) (colWord x k)) Bin.biasZ
def cross (x : ℕ) := mag (code 17 (colWord x 0) (colWord x 1)) Bin.biasZ

def price (r : Ticket) (i j : ℕ) :=
  frcN (typeOf r.graph (vertex i) (vertex j)) fun t =>
  frcN (value r.factor i j) fun s =>
    Jump.value s (slot 144 (Jump.select t) (slot 9 r.hint (Nat.add (Nat.mul 17 i) j)))

def prices (r : Ticket) :=
  addUp (fun j => addUp (fun i =>
    Bool.rec (motive := fun _ => ℕ) 0 (price r i j) (Nat.blt i j)) 17) 17

def diagonal (x : ℕ) := addUp (fun i => value x i i) 17

def revenue (r : Ticket) :=
  Nat.add (Nat.add 107881513663 (prices r)) (Nat.shiftLeft (diagonal r.factor) 14)
def charges :=
  Nat.add (Nat.mul 136 Bin.offset)
    (Nat.add (Nat.shiftLeft (Nat.mul 17 Bin.biasZ) 14) (Nat.shiftLeft 17 37))

def target : ℕ := Nat.shiftLeft 17 24
def correction (a b d : ℕ) :=
  Nat.mul 3 (Nat.add (Nat.add (Nat.mul a a) (Nat.mul b b)) (Nat.mul 2 (Nat.mul d d)))

def enough (p a b d : ℕ) :=
  let h := Nat.sub target (Nat.add a b)
  Nat.ble (Nat.add a b) target &&
    Nat.blt (Nat.add (Nat.mul 6144 charges) (correction a b d))
      (Nat.add (Nat.mul 6144 p) (Nat.mul h h))
def test (r : Ticket) :=
  valid r.factor && enough (revenue r) (first r.factor 0) (first r.factor 1) (cross r.factor)

end T17.Rank.Direct

