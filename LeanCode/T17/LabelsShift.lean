import T17.LabelsTransform
import T17.LabelsPrices

/-! Transfer a rounded sign certificate from the unit cube to its exact
closed chord domain. The origin and the end cuts are both included. -/
namespace T17.Labels.Floor
open T17.Separation.Poly CAP.Bernstein
noncomputable section

def Coordinates (m : ℕ) (v : Fin 3 → Expr) (x y z u r s : ℝ) : Prop :=
  ∀ i, (v i).value x y z = (m:ℝ) * ![u,r,s] i

def Safe (P : Params) (X Y : ℕ) : Prop :=
  ∀ x y z : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → z ∈ Set.Icc (0:ℝ) 1 →
    pEval P Y x y z ≤ 0 → 0 ≤ pEval P X x y z

theorem transfer {P : Params} {X Y W m n k c : ℕ} {e g : Expr}
    {v : Fin 3 → Expr} {u r s x y z d G : ℝ}
    (hp : 0 < m) (hc : 0 < c)
    (he : total e ≤ n) (hg : total g ≤ n)
    (hf : passes P X c W k (change m v n e) = true)
    (hf' : passes P Y c W k (change m v n g) = true)
    (h : Safe P X Y) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hv : Coordinates m v x y z u r s)
    (hd : 0 < d) (hG : e.value u r s = d * G) (haux : g.value u r s ≤ 0) :
    0 ≤ G :=
  have hm : 0 < (m:ℝ)^n := pow_pos (Nat.cast_pos.mpr hp) _
  have hc' : 0 < (c:ℝ) := Nat.cast_pos.mpr hc
  have hy' : pEval P Y x y z ≤ 0 :=
    nonpos_of_mul_nonpos_right
      (((sound hf' hx.1 hy.1 hz.1).trans_eq (change_eq _ _ _ _ _ _ _ _ hv hg)).trans
        (mul_nonpos_of_nonneg_of_nonpos hm.le haux)) hc'
  have lower := (mul_nonneg hc'.le (h _ _ _ hx hy hz hy')).trans
    ((sound hf hx.1 hy.1 hz.1).trans_eq (change_eq _ _ _ _ _ _ _ _ hv he))
  nonneg_of_mul_nonneg_right ((nonneg_of_mul_nonneg_right lower hm).trans_eq hG) hd

theorem coordinate {l h t : ℝ} (hh : l < h) (ht : t ∈ Set.Icc l h) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, l+(h-l)*x=t :=
  have hpos := sub_pos.mpr hh
  ⟨(t-l)/(h-l),
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right ht.2 l)⟩,
    by rw [mul_div_cancel₀ _ hpos.ne',add_sub_cancel]⟩

theorem forward {l h f : ℝ} {a b : T17.Separation.AnchorWitness}
    {p q : ℝ} (hx : p ≤ Gap.xFree) (hy : q ≤ Gap.xMin)
    (hl : l < h)
    (htest : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ u r s : ℝ,
        p+(2-p)*x=u → q+(2-q)*y=r → l+(h-l)*z=s →
        T17.Separation.checkSide u r s ≤ 0 →
        0 ≤ (h-s)*T17.Separation.price a l f u r s + (s-l)*T17.Separation.price b l f u r s) :
    Gap.Left a b l h f :=
  fun u hu r hr s hs hdet =>
    (coordinate (hx.trans_lt (by norm_num [Gap.xFree])) ⟨hx.trans hu.1,hu.2⟩).elim
      fun x ⟨hx',ex⟩ =>
    (coordinate (hy.trans_lt (by norm_num [Gap.xMin])) ⟨hy.trans hr.1,hr.2⟩).elim
      fun y ⟨hy',ey⟩ =>
    (coordinate hl hs).elim fun z ⟨hz,ez⟩ =>
      htest x hx' y hy' z hz u r s ex ey ez hdet

end
end T17.Labels.Floor

