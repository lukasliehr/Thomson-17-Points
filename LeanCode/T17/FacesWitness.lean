import T17.FacesSupport

/-! A20. Supporting normals for the triangles and exposed intervals. -/

noncomputable section
open scoped RealInnerProductSpace Classical
namespace T17.Pentagon

theorem expose {h b : ℝ} {w : V} {s : Labels} (hh : Height h) (hw : Sector w)
    (hx : 0 < w 0) (hb : Bounds h w b) (u : Group5) (hs : s.Nonempty)
    (he : ∀ j, j ∈ s ↔ Wins u h w b j) : s ∈ faces h := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hs,
    ρ u w, b, ?_, fun i => (support hh hw hx hb u i).1,
    fun i => (he i).trans ⟨level_of_win, (support hh hw hx hb u i).2⟩⟩
  intro e
  have hn : w = 0 := (ρ u).injective (e.trans (map_zero _).symm)
  exact hx.ne' (by simp [hn])

def slope := (1 - C 1) / S 1
theorem slope_pos : 0 < slope :=
  div_pos (by linarith [C_one_bounds.2]) S_one_pos
theorem slope_eq : C 1 + S 1 * slope = 1 := by
  rw [slope, mul_div_cancel₀ _ S_one_pos.ne']; ring

theorem expose_A {h : ℝ} (hh : Height h) (u : Group5) : TA u ∈ faces h := by
  let z := rad h / (1-h)
  let w : V := !₂[1,slope,z]
  have hz : 0 < z := div_pos hh.rad (sub_pos.mpr hh.lt)
  have ez : w 2 = z := by simp [w]
  have ex : w 0 = 1 := by simp [w]
  have ey : w 1 = slope := by simp [w]
  have hx : 0 < w 0 := by rw [ex]; norm_num
  have eq : C 1 * w 0 + S 1 * w 1 = w 0 := by simpa only [ex,ey,mul_one] using slope_eq
  have hw : Sector w := ⟨ey.symm ▸ slope_pos.le, by rw [ez]; exact hz.le, eq.le⟩
  have eu : upper h w = z := by
    have t : (1-h)*z = rad h := mul_div_cancel₀ _ (sub_pos.mpr hh.lt).ne'
    rw [upper,ex,ez]; linarith
  have em : middle w < z := by
    have t := (hw.middle_bounds hh hx).2
    rw [upper, ez] at eu
    exact lt_of_mul_lt_mul_left (by linarith : (1-h) * middle w < (1-h)*z) (sub_pos.mpr hh.lt).le
  refine expose hh hw hx ⟨ez.le,eu.le,em.le⟩ u (by simp [TA]) ?_
  intro j
  simp [Wins, TA, ez, eu, em.ne, eq]

theorem upper_middle {h y : ℝ} (hh : Height h) (hy : 0 ≤ y) (hy' : C 1 + S 1 * y ≤ 1) :
    ∃ w : V, Sector w ∧ w 0 = 1 ∧ w 1 = y ∧ upper h w = middle w ∧ w 2 < middle w := by
  let b := c + S 2 * y
  let z := (b - rad h) / h
  let w : V := !₂[1,y,z]
  have ex : w 0 = 1 := by simp [w]
  have ey : w 1 = y := by simp [w]
  have ez : w 2 = z := by simp [w]
  have em : middle w = b := by simp [middle,ex,ey,b]
  have hz : 0 < z := div_pos (by unfold b; linarith [mul_nonneg S_two_pos.1.le hy,
    hh.rhi, c_bounds.1]) hh.pos
  have hw : Sector w := ⟨by rw [ey]; exact hy,by rw [ez]; exact hz.le,
    by simpa [ex,ey] using hy'⟩
  have he : h*z = b - rad h := mul_div_cancel₀ _ hh.pos.ne'
  refine ⟨w,hw,ex,ey,by rw [upper,ex,ez,he,em];ring,?_⟩
  have t := (hw.middle_bounds hh (by rw [ex]; norm_num)).2
  rw [em,ex] at t
  rw [ez,em]
  exact lt_of_mul_lt_mul_left (by linarith : h*z < h*b) hh.pos.le

theorem expose_B {h : ℝ} (hh : Height h) (u : Group5) : TB u ∈ faces h := by
  obtain ⟨w,hw,ex,ey,eu,ez⟩ := upper_middle hh slope_pos.le slope_eq.le
  have eq : C 1 * w 0 + S 1 * w 1 = w 0 := by rw [ex,ey,mul_one,slope_eq]
  have hy : w 1 ≠ 0 := by rw [ey]; exact slope_pos.ne'
  refine expose hh hw (by rw [ex]; norm_num) ⟨ez.le,eu.le,le_rfl⟩ u (by simp [TB]) ?_
  intro j
  simp [Wins, TB, ez.ne, eu, eq, hy, or_assoc]

theorem expose_C {h : ℝ} (hh : Height h) (u : Group5) : TC u ∈ faces h := by
  obtain ⟨w,hw,ex,ey,eu,ez⟩ := upper_middle hh (le_refl 0) (by linarith [C_one_bounds.2])
  have eq : C 1 * w 0 ≠ w 0 := by rw [ex];linarith [C_one_bounds.2]
  refine expose hh hw (by rw [ex]; norm_num) ⟨ez.le,eu.le,le_rfl⟩ u (by simp [TC]) ?_
  intro j
  simp [Wins, TC, ez.ne, eu, eq, ey, or_comm]

theorem expose_triangle {h : ℝ} (hh : Height h) {s : Labels} (hs : s ∈ triangles) :
    s ∈ faces h := by
  obtain ⟨u,rfl|rfl|rfl⟩ := mem_tri.mp hs
  · exact expose_A hh u
  · exact expose_B hh u
  · exact expose_C hh u

/-- Add the two supporting normals.  Their common equality set is exactly
    the intersection.  Nonempty intersection and properness prevent cancellation. -/
theorem intersection {h : ℝ} {t t' : Labels} (ht : t ∈ faces h) (ht' : t' ∈ faces h)
    (hc : t.card = 3) (hs : (t ∩ t').Nonempty) : t ∩ t' ∈ faces h := by
  obtain ⟨_,_,v,b,_,hv,ev⟩ := Finset.mem_filter.mp ht
  obtain ⟨_,_,w,c,_,hw,ew⟩ := Finset.mem_filter.mp ht'
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hs,
    v+w,b+c,?_,?_,?_⟩
  · intro e
    have f (i : Fin 17) : ⟪v,X h i⟫ + ⟪w,X h i⟫ = 0 := by rw [← inner_add_left, e, inner_zero_left]
    obtain ⟨i,hi⟩ := hs
    obtain ⟨hi,hi'⟩ := Finset.mem_inter.mp hi
    have t0 : b + c = 0 := by rw [← (ev i).mp hi, ← (ew i).mp hi']; exact f i
    have ht0 : t = Finset.univ := Finset.eq_univ_of_forall
      (fun k => (ev k).mpr (by linarith [hv k,hw k,f k]))
    simp [ht0] at hc
  · exact fun i => by rw [inner_add_left]; exact add_le_add (hv i) (hw i)
  · intro i
    rw [Finset.mem_inter, ev, ew, inner_add_left]
    exact ⟨fun ⟨hv,hw⟩ => by rw [hv,hw], fun e =>
      ⟨by linarith [hv i,hw i],by linarith [hv i,hw i]⟩⟩

theorem expose_edge {h : ℝ} (hh : Height h) {s : Labels} (hs : s ∈ edges) : s ∈ faces h := by
  obtain ⟨t,ht,t',ht',rfl⟩ := edge_inter hs
  exact intersection (expose_triangle hh ht) (expose_triangle hh ht') (full_triangle t ht)
    (Finset.card_pos.mp (by rw [full_edge _ hs]; norm_num))

end T17.Pentagon

