import T17.Screen5Proof
import T17.ScreenDomain

/-! The original one-common interval contains the stronger one. -/
namespace T17.Screen6
open Screen5

theorem weaken_cell {t : ℝ} (h : (interval 10).Mem t) : (interval 4).Mem t :=
  ⟨h.1, h.2.trans (show ((1 : ℤ) : ℝ) / ((4 : ℤ) : ℝ) ≤
    ((59 : ℤ) : ℝ) / ((200 : ℤ) : ℝ) by norm_num)⟩

private theorem weaken_at {t : ℝ} (e : Bool) (n : ℕ) :
    (interval (Fin.ofNat 11 (pick true e n))).Mem t →
      (interval (Fin.ofNat 11 (pick false e n))).Mem t :=
  match e,n with
  | true,_ => id
  | false,0 => id
  | false,1 => weaken_cell
  | false,_+2 => id

theorem weaken {q : ℕ} {Y : Config} (h : InDomain true q Y) :
    InDomain false q Y :=
  fun i j hij => weaken_at (Labels.edge q i j) (Rank.common q i j) (h i j hij)

end T17.Screen6
