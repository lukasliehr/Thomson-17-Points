import T17.PackedLeaf

/-!
The homogeneous degree-11 basis generated from a chord segment.
Every polynomial identity in this generated file is checked by Lean.
-/
namespace T17.Packed.Bern
open Finset CAP.Wsos
noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def D : ℤ := 32 * 10^9

def weight (u v : ℝ) (i : Fin 12) := u^i.val * v^(11-i.val)

def value (u v : ℝ) (f : Fin 12 → ℤ) :=
  ∑ i, weight u v i * (f i : ℝ)

def c0 (_a _b : ℤ) : Fin 12 → ℤ := ![
  1,
  11,
  55,
  165,
  330,
  462,
  462,
  330,
  165,
  55,
  11,
  1]

theorem value0 (a b : ℤ) (u v : ℝ) :
    value u v (c0 a b) = ((a : ℝ)*v + (b : ℝ)*u)^0 * (u+v)^11 := by
  norm_num [value, weight, c0, Fin.sum_univ_succ]
  ring

def c1 (a b : ℤ) : Fin 12 → ℤ := ![
  1 * a^1 * b^0,
  10 * a^1 * b^0 + 1 * a^0 * b^1,
  45 * a^1 * b^0 + 10 * a^0 * b^1,
  120 * a^1 * b^0 + 45 * a^0 * b^1,
  210 * a^1 * b^0 + 120 * a^0 * b^1,
  252 * a^1 * b^0 + 210 * a^0 * b^1,
  210 * a^1 * b^0 + 252 * a^0 * b^1,
  120 * a^1 * b^0 + 210 * a^0 * b^1,
  45 * a^1 * b^0 + 120 * a^0 * b^1,
  10 * a^1 * b^0 + 45 * a^0 * b^1,
  1 * a^1 * b^0 + 10 * a^0 * b^1,
  1 * a^0 * b^1]

theorem value1 (a b : ℤ) (u v : ℝ) :
    value u v (c1 a b) = ((a : ℝ)*v + (b : ℝ)*u)^1 * (u+v)^10 := by
  norm_num [value, weight, c1, Fin.sum_univ_succ]
  ring

def c3 (a b : ℤ) : Fin 12 → ℤ := ![
  1 * a^3 * b^0,
  8 * a^3 * b^0 + 3 * a^2 * b^1,
  28 * a^3 * b^0 + 24 * a^2 * b^1 + 3 * a^1 * b^2,
  56 * a^3 * b^0 + 84 * a^2 * b^1 + 24 * a^1 * b^2 + 1 * a^0 * b^3,
  70 * a^3 * b^0 + 168 * a^2 * b^1 + 84 * a^1 * b^2 + 8 * a^0 * b^3,
  56 * a^3 * b^0 + 210 * a^2 * b^1 + 168 * a^1 * b^2 + 28 * a^0 * b^3,
  28 * a^3 * b^0 + 168 * a^2 * b^1 + 210 * a^1 * b^2 + 56 * a^0 * b^3,
  8 * a^3 * b^0 + 84 * a^2 * b^1 + 168 * a^1 * b^2 + 70 * a^0 * b^3,
  1 * a^3 * b^0 + 24 * a^2 * b^1 + 84 * a^1 * b^2 + 56 * a^0 * b^3,
  3 * a^2 * b^1 + 24 * a^1 * b^2 + 28 * a^0 * b^3,
  3 * a^1 * b^2 + 8 * a^0 * b^3,
  1 * a^0 * b^3]

theorem value3 (a b : ℤ) (u v : ℝ) :
    value u v (c3 a b) = ((a : ℝ)*v + (b : ℝ)*u)^3 * (u+v)^8 := by
  norm_num [value, weight, c3, Fin.sum_univ_succ]
  ring

def c5 (a b : ℤ) : Fin 12 → ℤ := ![
  1 * a^5 * b^0,
  6 * a^5 * b^0 + 5 * a^4 * b^1,
  15 * a^5 * b^0 + 30 * a^4 * b^1 + 10 * a^3 * b^2,
  20 * a^5 * b^0 + 75 * a^4 * b^1 + 60 * a^3 * b^2 + 10 * a^2 * b^3,
  15 * a^5 * b^0 + 100 * a^4 * b^1 + 150 * a^3 * b^2 + 60 * a^2 * b^3 + 5 * a^1 * b^4,
  6 * a^5 * b^0 + 75 * a^4 * b^1 + 200 * a^3 * b^2 + 150 * a^2 * b^3 + 30 * a^1 * b^4 + 1 * a^0 * b^5,
  1 * a^5 * b^0 + 30 * a^4 * b^1 + 150 * a^3 * b^2 + 200 * a^2 * b^3 + 75 * a^1 * b^4 + 6 * a^0 * b^5,
  5 * a^4 * b^1 + 60 * a^3 * b^2 + 150 * a^2 * b^3 + 100 * a^1 * b^4 + 15 * a^0 * b^5,
  10 * a^3 * b^2 + 60 * a^2 * b^3 + 75 * a^1 * b^4 + 20 * a^0 * b^5,
  10 * a^2 * b^3 + 30 * a^1 * b^4 + 15 * a^0 * b^5,
  5 * a^1 * b^4 + 6 * a^0 * b^5,
  1 * a^0 * b^5]

theorem value5 (a b : ℤ) (u v : ℝ) :
    value u v (c5 a b) = ((a : ℝ)*v + (b : ℝ)*u)^5 * (u+v)^6 := by
  norm_num [value, weight, c5, Fin.sum_univ_succ]
  ring

def c7 (a b : ℤ) : Fin 12 → ℤ := ![
  1 * a^7 * b^0,
  4 * a^7 * b^0 + 7 * a^6 * b^1,
  6 * a^7 * b^0 + 28 * a^6 * b^1 + 21 * a^5 * b^2,
  4 * a^7 * b^0 + 42 * a^6 * b^1 + 84 * a^5 * b^2 + 35 * a^4 * b^3,
  1 * a^7 * b^0 + 28 * a^6 * b^1 + 126 * a^5 * b^2 + 140 * a^4 * b^3 + 35 * a^3 * b^4,
  7 * a^6 * b^1 + 84 * a^5 * b^2 + 210 * a^4 * b^3 + 140 * a^3 * b^4 + 21 * a^2 * b^5,
  21 * a^5 * b^2 + 140 * a^4 * b^3 + 210 * a^3 * b^4 + 84 * a^2 * b^5 + 7 * a^1 * b^6,
  35 * a^4 * b^3 + 140 * a^3 * b^4 + 126 * a^2 * b^5 + 28 * a^1 * b^6 + 1 * a^0 * b^7,
  35 * a^3 * b^4 + 84 * a^2 * b^5 + 42 * a^1 * b^6 + 4 * a^0 * b^7,
  21 * a^2 * b^5 + 28 * a^1 * b^6 + 6 * a^0 * b^7,
  7 * a^1 * b^6 + 4 * a^0 * b^7,
  1 * a^0 * b^7]

theorem value7 (a b : ℤ) (u v : ℝ) :
    value u v (c7 a b) = ((a : ℝ)*v + (b : ℝ)*u)^7 * (u+v)^4 := by
  norm_num [value, weight, c7, Fin.sum_univ_succ]
  ring

def c9 (a b : ℤ) : Fin 12 → ℤ := ![
  1 * a^9 * b^0,
  2 * a^9 * b^0 + 9 * a^8 * b^1,
  1 * a^9 * b^0 + 18 * a^8 * b^1 + 36 * a^7 * b^2,
  9 * a^8 * b^1 + 72 * a^7 * b^2 + 84 * a^6 * b^3,
  36 * a^7 * b^2 + 168 * a^6 * b^3 + 126 * a^5 * b^4,
  84 * a^6 * b^3 + 252 * a^5 * b^4 + 126 * a^4 * b^5,
  126 * a^5 * b^4 + 252 * a^4 * b^5 + 84 * a^3 * b^6,
  126 * a^4 * b^5 + 168 * a^3 * b^6 + 36 * a^2 * b^7,
  84 * a^3 * b^6 + 72 * a^2 * b^7 + 9 * a^1 * b^8,
  36 * a^2 * b^7 + 18 * a^1 * b^8 + 1 * a^0 * b^9,
  9 * a^1 * b^8 + 2 * a^0 * b^9,
  1 * a^0 * b^9]

theorem value9 (a b : ℤ) (u v : ℝ) :
    value u v (c9 a b) = ((a : ℝ)*v + (b : ℝ)*u)^9 * (u+v)^2 := by
  norm_num [value, weight, c9, Fin.sum_univ_succ]
  ring

def c11 (a b : ℤ) : Fin 12 → ℤ := ![
  1 * a^11 * b^0,
  11 * a^10 * b^1,
  55 * a^9 * b^2,
  165 * a^8 * b^3,
  330 * a^7 * b^4,
  462 * a^6 * b^5,
  462 * a^5 * b^6,
  330 * a^4 * b^7,
  165 * a^3 * b^8,
  55 * a^2 * b^9,
  11 * a^1 * b^10,
  1 * a^0 * b^11]

theorem value11 (a b : ℤ) (u v : ℝ) :
    value u v (c11 a b) = ((a : ℝ)*v + (b : ℝ)*u)^11 * (u+v)^0 := by
  norm_num [value, weight, c11, Fin.sum_univ_succ]
  ring

def num1 (a b : ℤ) (i : Fin 12) : ℤ :=
  (-2048) * D^10 * c1 a b i +
  (1024) * D^8 * c3 a b i

def num2 (a b : ℤ) (i : Fin 12) : ℤ :=
  (-2048) * D^10 * c1 a b i +
  (3072) * D^8 * c3 a b i +
  (-768) * D^6 * c5 a b i

def num3 (a b : ℤ) (i : Fin 12) : ℤ :=
  (-2048) * D^10 * c1 a b i +
  (6144) * D^8 * c3 a b i +
  (-3840) * D^6 * c5 a b i +
  (640) * D^4 * c7 a b i

def num4 (a b : ℤ) (i : Fin 12) : ℤ :=
  (-2048) * D^10 * c1 a b i +
  (10240) * D^8 * c3 a b i +
  (-11520) * D^6 * c5 a b i +
  (4480) * D^4 * c7 a b i +
  (-560) * D^2 * c9 a b i

def num5 (a b : ℤ) (i : Fin 12) : ℤ :=
  (-2048) * D^10 * c1 a b i +
  (15360) * D^8 * c3 a b i +
  (-26880) * D^6 * c5 a b i +
  (17920) * D^4 * c7 a b i +
  (-5040) * D^2 * c9 a b i +
  (504) * D^0 * c11 a b i

def denom (a b : ℤ) (i : Fin 12) := 1024 * D^10 * c1 a b i

def num0 (a b : ℤ) (i : Fin 12) := 1024 * D^11 * c0 a b i

def num (a b : ℤ) : Option (Fin 5) → Fin 12 → ℤ
  | none => num0 a b
  | some k => ![num1 a b, num2 a b, num3 a b, num4 a b, num5 a b] k

end
end T17.Packed.Bern
