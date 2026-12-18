import T17.LabelsUpper
import T17.MapAtlas

/-! Geometry of a lone common neighbour. The angular-order premise concerns
only the link of each vertex. Regularity of the map rules out consecutive
rays, and C07 then gives both required one-neighbour bounds. -/
namespace T17.Labels
open scoped RealInnerProductSpace
noncomputable section

variable {Y : Config} {s : Nat} {i j c u : Vertex} {A : Drawing.Atlas}

def reads (A : Drawing.Atlas) (s : Nat) : Prop :=
  ∀ x y, A.edge x y ↔ augmented s x y = true

/-- Gaps measure shorter azimuthal angles. A nonconsecutive pair of
incident rays has a third incident ray on its shorter arc. -/
def angularOrder (A : Drawing.Atlas) (Y : Config) : Prop :=
  ∀ c, ∃ gap : Vertex → Vertex → ℝ,
    (∀ i j, A.edge i c → A.edge j c → i ≠ j →
      0 ≤ gap i j ∧ gap i j ≤ Real.pi ∧
      ip Y i j = Angle.prodAt (ip Y i c) (ip Y j c) (gap i j)) ∧
    (∀ i j, A.edge i c → A.edge j c → i ≠ j →
      A.turn i c ≠ j → A.turn j c ≠ i →
      ∃ u, A.edge u c ∧ i ≠ u ∧ j ≠ u ∧ gap i u + gap j u = gap i j)

theorem mem_common (h : reads A s) :
    u ∈ Links.common s i j ↔ A.edge i u ∧ A.edge j u := by
  simp only [Links.common, Links.neighbors, List.mem_filter, List.mem_finRange, true_and, h i u, h j u]

theorem no_turn (ha : A.Regular)
    (h : ∀ z, A.edge i z → A.edge j z → z = c)
    (hn : ¬ A.edge i j) (hi : A.edge i c) : A.turn i c ≠ j :=
  fun ht => (ha.short _ _ hi).elim
    (fun ⟨x,hx⟩ =>
      have he : x = j := hx.a.next.symm.trans ht
      hn (he ▸ ha.rev hx.c.edge))
    (fun ⟨x,v,hx⟩ =>
      have he : x = j := hx.a.next.symm.trans ht
      have hv : v = c := h v (ha.rev hx.d.edge) (he ▸ hx.c.edge)
      (hx.dist ha).2.2.2.2.1 hv.symm)

theorem range_of_edge (hy : realizes Y s) (hc : capped Y) {i j : Vertex}
    (h : augmented s i j = true) : ip Y i j ∈ Set.Icc Angle.a Angle.b :=
  ⟨contact_floor hy h,hc _ _ (endpoints_ne h)⟩

theorem one_ordered (hy : realizes Y s) (hc : capped Y) (ha : A.Regular)
    (hr : reads A s) (horder : angularOrder A Y) (hne : i ≠ j) (hn : ¬ A.edge i j)
    (hi : A.edge i c) (hj : A.edge j c)
    (h : ∀ z, A.edge i z → A.edge j z → z = c) (hpq : ip Y i c ≤ ip Y j c) :
    ip Y i j < 295/1000 ∧ (25/100 ≤ ip Y i j → ip Y i j + 1.172 < ip Y i c + ip Y j c) :=
  (horder c).elim fun gap ⟨hgap,harc⟩ =>
    have h1 := no_turn ha h hn hi
    have h2 := no_turn ha (fun z hx hy => h z hy hx) (fun e => hn (ha.rev e)) hj
    (harc i j hi hj hne h1 h2).elim fun u ⟨hu,hiu,hju,hadd⟩ =>
      have hh : ¬ A.edge i u ∨ ¬ A.edge j u :=
        or_iff_not_imp_left.mpr fun hui huj => (ha.ne hu) (h u (not_not.mp hui) huj)
      have piu := hgap _ _ hi hu hiu
      have pju := hgap _ _ hj hu hju
      have pij := hgap _ _ hi hj hne
      have ht : ip Y i j = Angle.prodAt (ip Y i c) (ip Y j c) (gap i u + gap j u) :=
        hadd.symm ▸ pij.2.2
      have hh' := hh.imp
        (fun h0 => piu.2.2.ge.trans (noncontact_ceiling hy hiu
          (Bool.eq_false_iff.mpr (fun e => h0 ((hr _ _).mpr e)))).le)
        (fun h0 => pju.2.2.ge.trans (noncontact_ceiling hy hju
          (Bool.eq_false_iff.mpr (fun e => h0 ((hr _ _).mpr e)))).le)
      have hk := Angle.one_common_of_gaps
        (range_of_edge hy hc ((hr _ _).mp hi))
        (range_of_edge hy hc ((hr _ _).mp hj))
        (range_of_edge hy hc ((hr _ _).mp hu)) hpq piu.1 pju.1
        (hadd.le.trans pij.2.1)
        (piu.2.2.ge.trans (hc _ _ hiu)) (pju.2.2.ge.trans (hc _ _ hju)) hh' ht
      ⟨hk.1,fun hz => by linarith only [hk.2 ((by norm_num : (1:ℝ)/4 ≤ 25/100).trans hz)]⟩

theorem geometry_of_order (hy : realizes Y s) (hc : capped Y) (ha : A.Regular)
    (hr : reads A s) (horder : angularOrder A Y) : Anchors.oneGeometry Y s :=
  fun i j c hne hn hm =>
    have he : ¬ A.edge i j := fun ht => Bool.false_ne_true (hn.symm.trans ((hr _ _).mp ht))
    have hmem : c ∈ Links.common s i j := hm.symm ▸ List.mem_cons_self ..
    have hpair := (mem_common hr).mp hmem
    have h : ∀ u, A.edge i u → A.edge j u → u = c :=
      fun u hui huj =>
        have h0 : u ∈ [c] := hm ▸ (mem_common hr).mpr ⟨hui,huj⟩
        List.mem_singleton.mp h0
    (le_total (ip Y i c) (ip Y j c)).elim
      (one_ordered hy hc ha hr horder hne he hpair.1 hpair.2 h)
      (fun hji =>
        have hswap : ip Y j i = ip Y i j := real_inner_comm _ _
        by simpa only [hswap, add_comm (ip Y j c) (ip Y i c)] using
          one_ordered hy hc ha hr horder hne.symm (fun h0 => he (ha.rev h0)) hpair.2 hpair.1
            (fun u hu hv => h u hv hu) hji)

theorem pilot_of_order (had : admissible Y) (hy : realizes Y s) (hc : capped Y)
    (hu : energy Y ≤ U) (hg : Anchors.separationGap Y s)
    (hz : Anchors.zeroChecks Y s) (ho : Anchors.oneChecks Y s)
    (ha : A.Regular) (hr : reads A s) (horder : angularOrder A Y) : Pilot.Upper Y s :=
  pilot_upper had hy hc hu hg hz ho (geometry_of_order hy hc ha hr horder)

end
end T17.Labels

