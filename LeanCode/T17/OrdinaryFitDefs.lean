import T17.OrdinaryModel

namespace T17.Anchors.PlainProof
noncomputable section
open T17.Anchors.Local

abbrev Band := Fin 6

def endpoint : Fin 7 → ℤ := ![-10000000000,-6500000000,-2400000000,1800000000,4500000000,6200000000,7340000001]

def left (i : Band) : ℝ := (endpoint i.castSucc : ℝ) / 10^10
def right (i : Band) : ℝ := (endpoint i.succ : ℝ) / 10^10
def axis (i : Band) (x : ℝ) := left i + (right i - left i)*x

structure Approximant where
  lower : Band → List ℤ
  slope : Band → List ℤ

def reading (c : List ℤ) (s : ℝ) := Rank.Zonal.eval s c / 2^76

def adjusted (f : Approximant) (w : Witness) (j : Band) (u v t : ℝ) :=
  root w u v t + multiplier w u * (reading (f.slope j) v * (t-u*v))

def active (f : Approximant) (w : Witness) (i j k : Band) (u v t : ℝ) :=
  reading (f.lower i) u + reading (f.lower j) v + reading (f.lower k) t -
   (adjusted f w j u v t + adjusted f w i v u t +
    adjusted f w k u t v + adjusted f w i t u v +
    adjusted f w k v t u + adjusted f w j t v u) -
   (bound w + τ w + 17 * Rank.Zonal.mass (weights w) / 680) - 2 / 10^10

def ActiveSign (f : Approximant) (w : Witness) (i j k : Band) : Prop :=
  ∀ x y z : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → z ∈ Set.Icc (0 : ℝ) 1 →
    0 ≤ Labels.Many.Δ (axis i x) (axis j y) (axis k z) →
    0 ≤ active f w i j k (axis i x) (axis j y) (axis k z)

end
end T17.Anchors.PlainProof


