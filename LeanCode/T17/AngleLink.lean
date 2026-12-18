import T17.AngleAzimuth
import T17.CapLinks

/-! Section 13. The actual configuration supplies the short-arc certificate
for every checked incidence, without separately assuming an angular order. -/
namespace T17.Angle.Azimuth
open Real Labels
open scoped RealInnerProductSpace
noncomputable section

variable {p q r t α β γ : ℝ}

theorem scale_range (hp : p ∈ Set.Icc a b) : Star.range (1000*p) :=
  ⟨by linarith only [show 33/100 ≤ p from hp.1], by linarith only [show p ≤ 734/1000 from hp.2]⟩

theorem scale_rad (p : ℝ) : Star.rad (1000*p) = 1000*√(1-p^2) := by
  rw [Star.rad,show 1000000-(1000*p)^2 = 1000^2*(1-p^2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

theorem scale_pair (hp : p ∈ Set.Icc a b) (q α : ℝ) :
    Star.pair (1000*p) (1000*q) α = 1000000 * prodAt p q α := by
  rw [Star.pair,prodAt,scale_rad,scale_rad,Real.sqrt_mul (rad_pos hp).le]
  ring

theorem scale_bound {c : Int} (hp : p ∈ Set.Icc a b)
    (h : prodAt p q α ≤ (c : ℝ) / 1000) :
    Star.pair (1000*p) (1000*q) α ≤ 1000*(c : ℝ) :=
  (scale_pair hp q α).trans_le (by linarith only [h])

theorem edge_bound (hp : p ∈ Set.Icc a b) (h : prodAt p q α ≤ b) :
    Star.pair (1000*p) (1000*q) α ≤ 1000*((734 : Int) : ℝ) :=
  scale_bound hp (h.trans (by norm_num [b]))

theorem skip_bound (hp : p ∈ Set.Icc a b) (h : prodAt p q α ≤ a) :
    Star.pair (1000*p) (1000*q) α ≤ 1000*((330 : Int) : ℝ) :=
  scale_bound hp (h.trans (by norm_num [a]))

theorem reverse_arc (h : ShortArc p q t) : ShortArc q p t :=
  let ⟨u,v,x,y,z,g,he⟩ := h
  ⟨v,u,z,y,x,g.reverse, by rw [he, Star.pair_swap, show x+y+z = z+y+x by ring]⟩

variable {R φ : Fin 6 → ℝ}

theorem Hex.half (g : Hex R φ) {i : Fin 6} (h : Short φ i) :
    ShortArc (R i) (R (i+1+1+1))
      (prodAt (R i) (R (i+1+1+1)) (φ i - φ (i+1+1+1))) :=
  let δ (j : Fin 6) := delta (φ j) (φ (j+1))
  have h₁ : Same (φ i - φ (i+1)) (δ i) := h.1.first
  have h₂ : Same (φ (i+1) - φ (i+1+1)) (δ (i+1)) := h.1.second
  have h₃ : Same (φ (i+1+1) - φ (i+1+1+1)) (δ (i+1+1)) := h.1.third
  have edge (j : Fin 6) :
      Star.pair (1000*R j) (1000*R (j+1)) (δ j) ≤ 1000*((734:Int):ℝ) :=
    edge_bound (g.domain j) ((prod_at_cos _ _ (cos_delta _ _)).trans_le (g.edge j).2)
  have pv := skip_bound (g.domain i)
    ((prod_at_cos _ _ (h₁.chain h₂).1.symm).trans_le (g.skip i))
  have qu := skip_bound (g.domain (i+1+1+1))
    ((prod_at_swap _ _ _).trans_le
      ((prod_at_cos _ _ (h₂.chain h₃).1.symm).trans_le (g.skip (i+1))))
  ⟨1000*R (i+1),1000*R (i+1+1),δ i,δ (i+1),δ (i+1+1),
    ⟨scale_range (g.domain _), scale_range (g.domain _), scale_range (g.domain _),
      scale_range (g.domain _), delta_nonneg _ _, delta_nonneg _ _, delta_nonneg _ _,
      h.2, edge i, edge (i+1), edge (i+1+1), pv, qu⟩,
    (congrArg (fun v => 1000000*v)
      (prod_at_cos _ _ h.1.travel_eq.1)).trans (scale_pair (g.domain i) _ _).symm⟩

theorem Hex.diameter (g : Hex R φ) :
    ShortArc (R 0) (R 3) (prodAt (R 0) (R 3) (φ 0 - φ 3)) := by
  obtain ⟨ψ,w,u,e⟩ := g.oriented
  exact
    have h₃ : prodAt (R 3) (R 0) (ψ 3-ψ 0) = prodAt (R 0) (R 3) (φ 0-φ 3) :=
      (prod_at_swap _ _ _).trans ((prod_at_cos _ _
        ((congrArg cos (neg_sub (ψ 0) (ψ 3))).symm.trans (cos_neg _))).trans (e 0 3))
    u.elim (fun h => (e 0 3) ▸ w.half h) (fun h => h₃ ▸ reverse_arc (w.half h))

/-- Rotate the six positions so that either endpoint of the kth opposite pair
starts at zero. -/
def pos (k : Fin 3) (i : Fin 6) : Fin 6 := (⟨k.val, by omega⟩ : Fin 6) + i

theorem index_ok : ∀ (k : Fin 3) (i : Fin 6),
    pos k i ≠ pos k (i+1) ∧ Links.consecutive (pos k i) (pos k (i+1)) = true ∧
    pos k i ≠ pos k (i+1+1) ∧ Links.consecutive (pos k i) (pos k (i+1+1)) = false :=
  by decide +kernel

theorem antipodes : ∀ k : Fin 3, pos k 0 = ⟨k.val, by omega⟩ ∧
    pos k 3 = ⟨k.val+3, by omega⟩ := by decide +kernel

variable {Y : Config} {r : Row} {f : Links.Fan}

/-- A purely geometric form. No assumption of phase order is needed. -/
theorem contacts_arc (ha : admissible Y) (z : Vertex) (j : Fin 6 → Vertex)
    (hr : ∀ i, ip Y z (j i) ∈ Set.Icc a b)
    (hc : ∀ i, ip Y (j i) (j (i+1)) ∈ Set.Icc a b)
    (hn : ∀ i, ip Y (j i) (j (i+1+1)) ≤ a) :
    ShortArc (ip Y z (j 0)) (ip Y z (j 3)) (ip Y (j 0) (j 3)) :=
  let ⟨ψ,hψ⟩ := coordinates (ha.2 (order.symm z))
  let u (i : Fin 6) := Y (order.symm (j i))
  let R := fun i => ip Y z (j i)
  let φ := fun i => ψ (u i)
  have he (i k : Fin 6) : ip Y (j i) (j k) = prodAt (R i) (R k) (φ i-φ k) :=
    hψ (u i) (u k) (ha.2 _) (ha.2 _)
  have hg : Hex R φ :=
    ⟨hr,fun i => he i (i+1) ▸ hc i, fun i => (he i (i+1+1)).ge.trans (hn i)⟩
  (he 0 3).symm ▸ hg.diameter

theorem fan_start (ha : admissible Y) (hc : capped Y) (hy : realizes Y r.additions)
    (hf : Links.fanOK r f = true) (k : Fin 3) :
    ShortArc (ip Y f.center (f.start k)) (ip Y f.center (f.finish k))
      (ip Y (f.start k) (f.finish k)) := by
  let j (i : Fin 6) := f.atPos (pos k i)
  exact
    have bound {i l : Vertex} (h : augmented r.additions i l = true) :
        ip Y i l ∈ Set.Icc a b :=
      ⟨contact_floor hy h, hc _ _ (endpoints_ne h)⟩
    have radial (i : Fin 6) : ip Y f.center (j i) ∈ Set.Icc a b :=
      bound ((Links.all_neighbors hf (j i)).mpr ⟨pos k i, rfl⟩)
    have adj (i : Fin 6) : ip Y (j i) (j (i+1)) ∈ Set.Icc a b :=
      bound ((Links.cycle_edges hf _ _).2.trans (index_ok k i).2.1)
    have off (i : Fin 6) : ip Y (j i) (j (i+1+1)) ≤ a :=
      have hw := (index_ok k i).2.2
      have he := Links.cycle_edges hf (pos k i) (pos k (i+1+1))
      (noncontact_ceiling hy (mt he.1.mp hw.1) (he.2.trans hw.2)).le
    by simpa only [j,(antipodes k).1,(antipodes k).2,Links.Fan.start,Links.Fan.finish]
      using contacts_arc ha f.center j radial adj off

theorem fan_arc (ha : admissible Y) (hc : capped Y) (hy : realizes Y r.additions)
    (hf : Links.fanOK r f = true) (k : Fin 3) :
    ShortArc (ip Y f.center (f.left k)) (ip Y f.center (f.right k))
      (ip Y (f.left k) (f.right k)) := by
  have h := fan_start ha hc hy hf k
  exact if hlt : f.start k < f.finish k then by
      simpa only [Links.Fan.left, Links.Fan.right, if_pos hlt] using h
    else
      have hs : ip Y (f.start k) (f.finish k) = ip Y (f.finish k) (f.start k) :=
        real_inner_comm _ _
      by simpa only [Links.Fan.left, Links.Fan.right, if_neg hlt, hs] using reverse_arc h

/-- Full A17 geometry for every listed fan. The combinatorial input is
the verified induced six-cycle. Its geometric order was proved above. -/
theorem arcs (ha : admissible Y) (hc : capped Y) (hr : r ∈ targets)
    (hy : realizes Y r.additions) : HasArcs Y r :=
  fun _ hf hg => fan_arc ha hc hy (Links.valid_fan hr hf hg)

end
end T17.Angle.Azimuth

namespace T17
open Labels

theorem hasArcs_of_realizes {Y : Config} {r : Row} (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hr : r ∈ targets) (hy : realizes Y r.additions) : HasArcs Y r :=
  Angle.Azimuth.arcs ha
    (fun i j hn => (hc _ _ (order.symm.injective.ne hn)).trans (by norm_num)) hr hy

theorem starLaws_of_realizes {Y : Config} {r : Row} (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hr : r ∈ targets) (hy : realizes Y r.additions) : starLaws Y r :=
  (hasArcs_of_realizes ha hc hr hy).laws

end T17

#print axioms T17.hasArcs_of_realizes
#print axioms T17.starLaws_of_realizes
