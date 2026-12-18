import T17.Screen5Types
import T17.ScreenDomainAnchor

/-! The integer selector in the C10 one-box checker is justified on
the whole graph population. No permutation into the survivor list is used. -/
noncomputable section
namespace T17.Screen5

def pick (s e : Bool) (n : ℕ) :=
  if e then n else if s && Nat.beq n 1 then 10 else 3+n

def scale (n : ℕ) : ℤ := 266+734*(n : ℤ)
def lower (e : Bool) (n : ℕ) : ℤ :=
  if e then (if n = 0 then 560 else 330)*scale n
  else 217800*(n : ℤ)-1000*scale n
def upper (s e : Bool) (n : ℕ) : ℤ :=
  if e then 734 else if n = 0 then -230 else if n = 1 then (if s then 250 else 295) else 330

/-- All eleven rational endpoints, including the weaker and stronger
one-common slots, agree exactly with the analytic bounds. -/
theorem raw_table : ∀ (s e : Bool) (n : Fin 7), (e = true → n.val ≤ 2) →
    let k := pick s e n.val
    let a := interval (Fin.ofNat 11 k)
    k < 11 ∧ 0 < a.m ∧ 0 < a.n ∧
    a.l * (1000 * scale n.val) = lower e n.val * a.m ∧
    a.h * 1000 = upper s e n.val * a.n := by decide +kernel

theorem scale_val (n : ℕ) : (scale n : ℝ) = 266 + 734*(n : ℝ) := by
  simp only [scale,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]

theorem scale_pos (n : ℕ) : 0 < (scale n : ℝ) :=
  (show 0 < 266+734*(n : ℝ) by positivity).trans_eq (scale_val n).symm

theorem interval_selection_sound {s e : Bool} {n : ℕ} {t : ℝ}
    (hn : n < 7) (he : e = true → n ≤ 2)
    (hl : (lower e n : ℝ) ≤ 1000*t*scale n)
    (hu : 1000*t ≤ (upper s e n : ℝ)) :
    (interval (Fin.ofNat 11 (pick s e n))).Mem t :=
  let a := interval (Fin.ofNat 11 (pick s e n))
  let ⟨_,hm,hv,h₁,h₂⟩ := raw_table s e ⟨n,hn⟩ he
  have hm' : 0 < (a.m : ℝ) := Int.cast_pos.mpr hm
  have hv' : 0 < (a.n : ℝ) := Int.cast_pos.mpr hv
  have e₁ : (a.l : ℝ) * (1000*(scale n : ℝ)) = (lower e n : ℝ) * a.m := by exact_mod_cast h₁
  have e₂ : (a.h : ℝ) * 1000 = (upper s e n : ℝ) * a.n := by exact_mod_cast h₂
  ⟨(div_le_iff₀ hm').mpr
    (le_of_mul_le_mul_right (by linarith only [e₁,mul_le_mul_of_nonneg_right hl hm'.le])
      (show 0 < 1000*(scale n : ℝ) from mul_pos (by norm_num) (scale_pos _))),
   (le_div_iff₀ hv').mpr (by linarith only [e₂,mul_le_mul_of_nonneg_right hu hv'.le])⟩

variable {Y : Config} {q : ℕ} {i j : Fin 17}

theorem slot_valid (strong : Bool) (hv : Rank.ValidCounts q) (hij : i < j) :
    select strong q i j < 11 :=
  have hn := (Rank.common_le q i j).trans (hv.deg i).2
  (raw_table strong (Labels.edge q i j)
    ⟨Rank.common q i j, Nat.lt_succ_of_le hn⟩ (hv.adj _ _ hij)).1

end T17.Screen5
