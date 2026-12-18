import T17.RankCurve

/-! A dyadic coefficient checker for a single line segment. -/
noncomputable section
namespace T17.Rank.Curve
open CAP.UniPos CAP.Enum Finset

def params : PParams := ⟨9,192,192,448,10,1048576,0⟩

def index (v : ℕ) (a : Node) : ℤ := 1000*a.k - 1024*Poly.offset v + 2^20

def pack (f : ℕ → ℤ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i n =>
    Nat.add n (Nat.shiftLeft ((f i + 2^191).toNat) (Nat.mul i 192))) 10

def check (v : ℕ) (a b : Node) (cuts : List ℕ) : Bool :=
  let c := coeff v a b
  let z := pack c
  decide (a.k < b.k) &&
  (decide (0 ≤ index v a) &&
  (decide (0 ≤ index v b) &&
  (allBelow (fun k => coefZG params z k == c k) 10 &&
   checkPoly params z (index v a).toNat (cuts ++ [(index v b).toNat]))))

private theorem last (l : List ℕ) (n m : ℕ) : lastCut n (l ++ [m]) = m := by
  induction l generalizing n with
  | nil => rfl
  | cons k l ih => exact ih k

private theorem index_real {v : ℕ} {a : Node} (h : 0 ≤ index v a) :
    (((index v a).toNat : ℝ) - params.off)/2^params.s =
      (1000*a.k - 1024*(Poly.offset v : ℝ)) / 1024 := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h, index, params]
  norm_num

theorem check_sound {v : ℕ} {a b : Node} {l : List ℕ} (hc : check v a b l = true)
    {t : ℝ} (ha : (a.k:ℝ) ≤ 1024*t) (hb : 1024*t ≤ (b.k:ℝ)) :
    localBound v a b t := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨_,hl,hu,he,hp⟩ := hc
  have hs : pEvalG params (pack (coeff v a b)) (coord v t) = Poly.eval (coeff v a b) (coord v t) :=
    sum_congr rfl fun i hi => by rw [eq_of_beq ((allBelow_iff _ _).mp he i (mem_range.mp hi))]
  have hlo : (((index v a).toNat : ℝ) - params.off)/2^params.s ≤ coord v t := by
    rw [index_real hl, coord]
    linarith only [ha]
  have hhi : coord v t ≤ (((index v b).toNat : ℝ) - params.off)/2^params.s := by
    rw [index_real hu, coord]
    linarith only [hb]
  exact of_sign ((checkPoly_sound _ _ _ _ hp _ hlo (by rw [last]; exact hhi)).1.trans_eq hs)

def above (a : Node) (z m : ℤ) := m ≤ a.q + 32*z*a.k

def supports (v : ℕ) (z m : ℤ) (t : ℝ) :=
  supportUnit * m ≤ 100 * h3.price v t - t^2 + 2*(unit * z*t)

theorem segment {v : ℕ} {a b : Node} {l : List ℕ} (hc : check v a b l = true)
    {t : ℝ} (ha : (a.k:ℝ) ≤ 1024*t) (hb : 1024*t ≤ (b.k:ℝ)) {z m : ℤ}
    (h1 : above a z m) (h2 : above b z m) : supports v z m t :=
  have h : (a.k:ℝ) < b.k :=
    by exact_mod_cast (show a.k < b.k from of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1)
  have h3' := check_sound hc ha hb
  have hx : (m:ℝ) ≤ a.q + 32*(z:ℝ)*a.k := by exact_mod_cast (show m ≤ _ from h1)
  have hy : (m:ℝ) ≤ b.q + 32*(z:ℝ)*b.k := by exact_mod_cast (show m ≤ _ from h2)
  by
    unfold supports supportUnit unit
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
    linarith only [show ((b.q:ℝ) - a.q) * (1024*t - a.k) ≤
      ((b.k:ℝ) - a.k) * (2^38 * (100 * h3.price v t - t^2) - a.q) from h3',
      mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha)]

end T17.Rank.Curve

