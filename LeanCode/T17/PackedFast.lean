import CAP.Core.Force
import T17.PackedV34Data

/-!
Degree-five tree arithmetic in natural numbers. Every row of a rank factor
uses 17 lanes of 40 bits. The dense and strided views of the row produce all
289 products in a single multiplication. The extraction of chords, factors
and hints involves only kernel primitives on natural numbers.
-/
namespace T17.Fast
open CAP

noncomputable section

def addUp (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j v => Nat.add v (f j)) n

def sparse (x : ℕ) :=
  Nat.land (Nat.mul x (ones 680 17)) (Nat.mul (mask 40) (ones 720 17))

def dense (n j : ℕ) :=
  Nat.land (slot 680 n j) (Nat.mul 65535 (ones 40 17))

def gridOnes := Nat.mul (ones 40 17) (ones 720 17)

def product (x y : ℕ) :=
  Nat.sub (Nat.add (Nat.mul x y) (Nat.mul 2147483648 gridOnes))
    (Nat.mul 32768 (Nat.add (Nat.mul x (ones 720 17)) (Nat.mul (ones 40 17) y)))

def biasedGram (n start r : ℕ) :=
  Nat.add (Nat.mul (Nat.sub 17179869184 (Nat.mul 1073741824 r)) gridOnes)
    (addUp r fun j => frcN (dense n (Nat.add start j)) fun x => product x (sparse x))

def address := 0x97cba392d8dc26591a843da571983bd5c72a8c419e8e2684a62f0579b859ebd9445a08f27033978aa93c5606f16fb3576a94bc9a29027837998ba54259092589c05dedd65ae54e95419c64912803b9b8ca5c29928823817a47117fbb5b6c95ba952681379749722883f9d8da642d94892401b8b84a1c4861efd75b658eb551a44fe6d2d9246e2590439f8ea6c31968a2481f8d85a240d84812

def diag (G : ℕ) := addUp 17 fun i => slot 40 G (Nat.mul 19 i)

def s5 (a b c d e : ℕ) := Nat.add (Nat.add (Nat.add a b) (Nat.add c d)) e

def negatives (a b c d e : ℕ) :=
  s5 (Nat.sub 17179869184 a) (Nat.sub 17179869184 b) (Nat.sub 17179869184 c)
    (Nat.sub 17179869184 d) (Nat.sub 17179869184 e)

def combine (cols : ℕ → ℕ) (a b c d e : ℕ) :=
  let S := ones 64 384
  let all := s5 a b c d e
  let allC := s5 (cols 1) (cols 2) (cols 3) (cols 4) (cols 5)
  let pos := Nat.add
    (Nat.add (Nat.mul 27381885734412615680 S) (Nat.mul 1073741824 (cols 0)))
    (s5 (Nat.mul a (cols 1)) (Nat.mul b (cols 2)) (Nat.mul c (cols 3))
      (Nat.mul d (cols 4)) (Nat.mul e (cols 5)))
  Nat.sub pos (Nat.add (Nat.mul 17179869184 allC) (Nat.mul (Nat.mul 268435456 all) S))

def bad := 5192296858534827628530496329220096

def block (A lo hi hint neg : ℕ) : ℕ :=
  let start := Nat.mul lo 12
  let count := Nat.mul (Nat.sub hi lo) 12
  let sliced := Nat.land (Nat.shiftRight A (Nat.mul 64 start)) (mask (Nat.mul 64 count))
  frcN (slot 64 A (Nat.add hint start)) fun x =>
    frcN (ones 64 count) fun S =>
      let flags := Nat.mul 9223372036854775808 S
      let shifted := Nat.add sliced (Nat.mul (Nat.sub 9223372036854775808 x) S)
      if Nat.blt lo hi && Nat.ble hi 32 && Nat.blt hint count && Nat.blt x 9223372036854775808 &&
          Nat.beq (Nat.land shifted flags) flags
      then Nat.sub (Nat.add x 17179869184) neg else bad

def contribution (cols : ℕ → ℕ) (a b c d e lo hi hint : ℕ) :=
  frcN (negatives a b c d e) fun neg =>
    if Nat.blt (Nat.add (s5 a b c d e) (Nat.mul 2 neg)) 102005473280
    then frcN (combine cols a b c d e) fun A => block A lo hi hint neg
    else bad

def pair (slots box hints g₁ g₂ g₃ g₄ g₅ i : ℕ) :=
  frcN (slot 9 address i) fun addr =>
    frcN (slot 4 slots i) fun j =>
      contribution (V34Batch.colData j) (slot 40 g₁ addr) (slot 40 g₂ addr)
        (slot 40 g₃ addr) (slot 40 g₄ addr) (slot 40 g₅ addr)
        (Nat.mod (slot 6 box (Nat.mul 2 i)) 33)
        (Nat.mod (slot 6 box (Nat.add (Nat.mul 2 i) 1)) 33) (slot 9 hints i)

def totalOK (sum trace : ℕ) :=
  Nat.blt sum bad &&
    Nat.blt
      (Nat.add 7641737018725994393128402944
        (Nat.mul 1000000000
          (Nat.add 627189300842586963968 (Nat.mul 67108864 trace))))
      (Nat.mul 1000000000 (Nat.add sum 97998327891581992960))

def check (slots n : ℕ) :=
  let r := Nat.shiftRight n 1632
  frcN (biasedGram r 0 9) fun g₁ =>
  frcN (biasedGram r 9 3) fun g₂ =>
  frcN (biasedGram r 12 4) fun g₃ =>
  frcN (biasedGram r 16 3) fun g₄ =>
  frcN (biasedGram r 19 2) fun g₅ =>
    let tr := s5 (diag g₁) (diag g₂) (diag g₃) (diag g₄) (diag g₅)
    frcN (addUp 136 (pair slots (Nat.land n (mask 1632)) (Nat.shiftRight n 15912)
      g₁ g₂ g₃ g₄ g₅)) fun sum => totalOK sum tr

end
end T17.Fast
