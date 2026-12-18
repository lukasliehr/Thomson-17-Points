import T17.RankNatural
import CAP.Core.Force

/-!
# C10. Store only two compact 17-by-17 matrices.
Each input has 32 bits per biased entry, row major. Compute all 17
inner products for each row in one convolution. The middle coefficient
of every group of 17 digits is extracted with a mask and gathered by
a second product. This is a proposal only. The ordinary Lean checker
still checks all bounds and the product in the expanded witness.
-/
noncomputable section
namespace T17.Rank.Fast
open CAP CAP.PSD

structure Small where
  graph : ℕ
  B : ℕ
  Z : ℕ
  h : ℤ
  z : ℕ
  threshold : ℤ

namespace Small
def spread (k x : ℕ) :=
  frcN x fun s =>
    Nat.land (Nat.lor s (Nat.shiftLeft s (Nat.mul 104 k)))
      (Nat.mul (mask (Nat.mul 32 k)) (ones (Nat.mul 136 k) (Nat.div (Nat.add 288 k) k)))

def widen (n : ℕ) :=
  spread 1 (spread 2 (spread 4 (spread 8 (spread 16 (spread 32
    (spread 64 (spread 128 (spread 256 n))))))))

def expand (n : ℕ) :=
  Nat.add (widen n) (Nat.mul (Nat.sub bias 2147483648) (ones width 289))

/-- Gather slot 16, 33, ... of the row convolutions. -/
def centers (n : ℕ) :=
  let s := Nat.land (Nat.shiftRight n 2176) (Nat.mul (mask width) (ones 2312 17))
  Nat.land (Nat.shiftRight (Nat.mul s (ones 2176 17)) 34816) (mask 2312)

def generate (b z : ℕ) :=
  let o := ones width 17
  frcN (centers (Nat.mul z o)) fun sums =>
    let c := Nat.mul (Nat.add bias (Nat.mul 17 (Nat.mul bias bias))) o
    addUp (fun i =>
      frcN (slot 2312 b i) fun r =>
        let p := centers (Nat.mul (revP width r 17) z)
        let q := Nat.mul bias (Nat.add sums (Nat.mul (terms r) o))
        Nat.shiftLeft (Nat.sub (Nat.add p c) q) (Nat.mul 2312 i)) 17

def toPacked (s : Small) : Packed :=
  ⟨s.graph, expand s.B, expand s.Z, generate (expand s.B) (expand s.Z),s.h,s.z,s.threshold⟩

def withPacked (f : Packed → Bool) (s : Small) : Bool :=
  frcN (expand s.B) fun b =>
  frcN (expand s.Z) fun z =>
  frcN (generate b z) fun y =>
    f ⟨s.graph,b,z,y,s.h,s.z,s.threshold⟩

theorem force3 (b z : ℕ) (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ → ℕ → Bool) :
    (frcN b fun x => frcN z fun y => frcN (g x y) (f x y)) = f b z (g b z) :=
  rfl

theorem withPacked_eq (f : Packed → Bool) (s : Small) :
    withPacked f s = f s.toPacked :=
  force3 (expand s.B) (expand s.Z) generate (fun x y w => f ⟨s.graph,x,y,w,s.h,s.z,s.threshold⟩)

theorem discard {xs : List Small} {f : Packed → Bool}
    (hf : ∀ p, f p = true → Record.Eliminated p.graph)
    (h : CAP.Enum.allList (withPacked f) xs = true) : Discards (xs.map Small.graph) :=
  fun _ hq =>
    let ⟨w,hw,eq⟩ := List.mem_map.mp hq
    eq ▸ hf w.toPacked ((withPacked_eq f w).symm.trans ((CAP.Enum.allList_iff _ _).mp h _ hw))

end Small
end T17.Rank.Fast
#print axioms T17.Rank.Fast.Small.discard

