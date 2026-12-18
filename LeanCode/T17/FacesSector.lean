import T17.Symmetry

/-! A20. Symmetric reduction of a normal and sharp bounds on the exposed vertices. -/

noncomputable section
open scoped RealInnerProductSpace
open DihedralGroup

namespace T17.Pentagon

structure Sector (w : V) : Prop where
  y : 0 ≤ w 1
  z : 0 ≤ w 2
  band : C 1 * w 0 + S 1 * w 1 ≤ w 0

theorem dot_r (w : V) (i : Idx) : ⟪w, R i⟫ = C i * w 0 + S i * w 1 :=
  by rw [dot]; simp [R,mul_comm]

theorem sector_normal (v : V) : ∃ (u : Group5) (w : V), v = ρ u w ∧ Sector w := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i : Idx => ⟪v,R i⟫) Finset.univ_nonempty
  obtain ⟨b,hb⟩ : ∃ b : Flip, 0 ≤ sign b * v 2 := by
    rcases le_total 0 (v 2) with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨flip, by simpa using h⟩
  obtain ⟨g,he,hg⟩ : ∃ g : DihedralGroup 5, perm g 0 = i ∧
      ⟪v, R (perm g (-1))⟫ ≤ ⟪v, R (perm g 1)⟫ := by
    rcases le_total ⟪v,R (i + -1)⟫ ⟪v,R (i + 1)⟫ with h | h
    · exact ⟨r i, by simp [perm], h⟩
    · exact ⟨sr (-i), by simp [perm], by simpa [perm, add_comm] using h⟩
  let u : Group5 := (g,b)
  let w := (ρ u).symm v
  have hv : ρ u w = v := (ρ u).apply_symm_apply v
  have hw (j : Idx) : ⟪w,R j⟫ = ⟪v,R (perm g j)⟫ := by
    rw [← (ρ u).inner_map_map w, hv, ρ_R]
  refine ⟨u,w,hv.symm,?_,?_,?_⟩
  · rw [← hw, ← hw, dot_r, dot_r, C_neg, S_neg] at hg
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ S 1 * w 1) S_one_pos
  · rw [← dot_P, ← (ρ u).inner_map_map w, hv, ρ_P, real_inner_smul_right, dot_P]
    exact hb
  · have t : ⟪w,R 1⟫ ≤ ⟪w,R 0⟫ := by
      rw [hw,hw,he]; exact hi _ (Finset.mem_univ _)
    simpa only [dot_r, C_zero, S_zero, zero_mul, add_zero, one_mul] using t

theorem S_two_pos : 0 < S 2 ∧ S 2 < S 1 :=
  have e : S 2 = 2 * C 1 * S 1 := by rw [show (2:Idx) = 1+1 by decide, S_add]; ring
  by rw [e]; constructor <;> nlinarith [C_one_bounds.1, C_one_bounds.2, S_one_pos]

theorem Sector.x {w : V} (hw : Sector w) : 0 ≤ w 0 :=
  nonneg_of_mul_nonneg_right
    (by linarith [hw.band, mul_nonneg S_one_pos.le hw.y] : 0 ≤ (1-C 1) * w 0)
    (by linarith [C_one_bounds.2])

def middle (w : V) : ℝ := c * w 0 + S 2 * w 1
def upper (h : ℝ) (w : V) : ℝ := rad h * w 0 + h * w 2

structure Height (h : ℝ) : Prop where
  lo : 60 / 100 < h
  hi : h < 61 / 100
  rlo : 79 / 100 < rad h
  rhi : rad h < 80 / 100

theorem Height.of_bracket {h : ℝ} (a₀ : H < h) (a₁ : h < H + 3 / 10^107) : Height h :=
  have lo : 60 / 100 < h := lt_trans (by norm_num [H]) a₀
  have hi : h < 61 / 100 := lt_trans a₁ (by norm_num [H])
  have rs : rad h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (by nlinarith)
  have rn : 0 ≤ rad h := Real.sqrt_nonneg _
  ⟨lo, hi, by nlinarith, by nlinarith⟩

theorem Height.pos {h : ℝ} (hh : Height h) : 0 < h := by linarith [hh.lo]
theorem Height.lt {h : ℝ} (hh : Height h) : h < 1 := by linarith [hh.hi]
theorem Height.rad {h : ℝ} (hh : Height h) : 0 < rad h := by linarith [hh.rlo]

theorem Sector.middle_bounds {h : ℝ} {w : V} (hw : Sector w) (hh : Height h) (hx : 0 < w 0) :
    rad h * w 0 < middle w ∧ (1-h) * middle w < rad h * w 0 :=
  have m1 : rad h * w 0 < middle w := by
    unfold middle
    linarith [mul_lt_mul_of_pos_right (hh.rhi.trans c_bounds.1) hx, mul_nonneg S_two_pos.1.le hw.y]
  have m2 : middle w < 16 / 10 * w 0 := by
    unfold middle
    linarith [hw.band, mul_le_mul_of_nonneg_right S_two_pos.2.le hw.y,
      mul_lt_mul_of_pos_right c_bounds.2 hx, mul_lt_mul_of_pos_right C_one_bounds.1 hx]
  have mpos := (mul_pos hh.rad hx).trans m1
  ⟨m1, by linarith [mul_lt_mul_of_pos_right hh.lo mpos, mul_lt_mul_of_pos_right hh.rlo hx]⟩

theorem Sector.near {w : V} (hw : Sector w) (hx : 0 < w 0) (i : Idx) :
    ⟪w,R i⟫ ≤ w 0 ∧ (⟪w,R i⟫ = w 0 ↔
      i = 0 ∨ i = 1 ∧ C 1 * w 0 + S 1 * w 1 = w 0) :=
  have a : C 1 * w 0 < w 0 := by linarith [mul_lt_mul_of_pos_right C_one_bounds.2 hx]
  have f : 0 < c * w 0 := mul_pos (by linarith [c_bounds.1]) hx
  have g : 0 < C 1 * w 0 := mul_pos (by linarith [C_one_bounds.1]) hx
  have e : S 2 * w 1 ≤ S 1 * w 1 := mul_le_mul_of_nonneg_right S_two_pos.2.le hw.y
  have k := mul_nonneg S_two_pos.1.le hw.y
  by rw [dot_r]
     rcases idx_cases i with rfl|rfl|rfl|rfl|rfl <;>
       simp (config := {decide := true}) [C_neg, S_neg, C_two] <;>
       first | exact hw.band | constructor <;> linarith [hw.band, mul_nonneg S_one_pos.le hw.y]

theorem Sector.far {w : V} (hw : Sector w) (hx : 0 < w 0) (i : Idx) :
    -⟪w,R i⟫ ≤ middle w ∧ (-⟪w,R i⟫ = middle w ↔
      i = -2 ∨ i = 2 ∧ w 1 = 0) :=
  have g : 28 / 100 * w 0 < C 1 * w 0 := mul_lt_mul_of_pos_right C_one_bounds.1 hx
  have f := mul_lt_mul_of_pos_right c_bounds.1 hx
  have k := mul_nonneg S_two_pos.1.le hw.y
  by rw [dot_r, middle]
     rcases idx_cases i with rfl|rfl|rfl|rfl|rfl <;>
       simp (config := {decide := true}) [C_neg, S_neg, C_two] <;>
       constructor <;> try linarith [hw.band, mul_nonneg S_one_pos.le hw.y]
     exact ⟨fun h => (mul_eq_zero.mp (show S 2 * w 1 = 0 by linarith)).resolve_left S_two_pos.1.ne',
       fun h => by simp [h]⟩

theorem Sector.south {h : ℝ} {w : V} (hw : Sector w) (hh : Height h)
    (hx : 0 < w 0) (b : ℝ) (hu : upper h w ≤ b) (hm : middle w ≤ b) :
    rad h * w 0 - h * w 2 < b := by
  unfold upper at hu
  rcases hw.z.eq_or_lt with e|e
  · linarith [(hw.middle_bounds hh hx).1, show h * w 2 = 0 by rw [← e,mul_zero]]
  · linarith [mul_pos hh.pos e]

theorem Sector.no_tie {h : ℝ} {w : V} (hw : Sector w) (hh : Height h)
    (hx : 0 < w 0) (b : ℝ) (hu : upper h w ≤ b) (hz : w 2 = b) (hm : middle w ≤ b) :
    middle w < b := by
  unfold upper at hu
  exact hm.lt_of_ne (fun e => by rw [← e] at hz; rw [hz, ← e] at hu; linarith [(hw.middle_bounds hh hx).2])

theorem Sector.vert {w : V} (hw : Sector w) (hx : w 0 = 0) (hne : w ≠ 0) :
    w = w 2 • P ∧ 0 < w 2 :=
  have hy : w 1 = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by simpa [hx] using hw.band : S 1 * w 1 ≤ 0) S_one_pos) hw.y
  have e : w = w 2 • P := by simpa only [hx,hy,zero_smul,zero_add] using decomp w
  ⟨e, hw.z.lt_of_ne (fun h => hne (by rw [e, ← h, zero_smul]))⟩

end T17.Pentagon

