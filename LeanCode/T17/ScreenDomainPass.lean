import T17.ScreenDomain
import T17.ScreenDomainOrder
import T17.Screen5Proof
import T17.MapDomain
import T17.Minimizer

/-! C03 and A11 input transfer for the common C10 domain. -/
noncomputable section
namespace T17.Screen5
open Drawing Counts Finset
open scoped RealInnerProductSpace

variable {Y : Config} {q : ℕ}

theorem short_gap (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ U)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) (hp : Labels.Gap.Prices) : Rank.shortGap Y :=
  fun i j hij hz =>
    or_iff_not_imp_left.mpr fun hl => le_of_not_gt fun hr =>
      have ht : gram Y i j ∈ Set.Icc Labels.Gap.start Labels.Gap.stop :=
        ⟨(show Labels.Gap.start ≤ -(14/100) by norm_num [Labels.Gap.start]).trans
          (le_of_not_ge hl),hr.le⟩
      let ⟨w,z,u,v,hw,hz',hi,hcell⟩ := Labels.Gap.coverage hp _ ht
      Labels.Gap.reject ha hs hu hij ht (fun _ _ he => (hc _ _ he).trans
        (by norm_num [Labels.Gap.top]))
          (fun k hk => not_both hk (fun hm =>
            Finset.notMem_empty k ((card_eq_zero.mp hz) ▸ hm))) hw hz' hi hcell

theorem one_permute (ho : OneGeometry Y) (σ : Equiv.Perm Label) :
    OneGeometry (Y ∘ σ) :=
  have mem (i j : Label) : σ j ∈ neighbors Y (σ i) ↔ j ∈ neighbors (Y ∘ σ) i := by
    simp only [mem_neighbors,gram,Function.comp_apply,ne_eq,σ.injective.eq_iff]
  fun i j c hij hn hm =>
    have h : joint Y (σ i) (σ j) = {σ c} :=
      Finset.ext fun k => (σ.surjective k).elim fun l hl =>
        have e : σ l ∈ joint Y (σ i) (σ j) ↔ l ∈ joint (Y ∘ σ) i j :=
          mem_inter.trans ((and_congr (mem i l) (mem j l)).trans mem_inter.symm)
        by simp only [← hl,e,hm,mem_singleton,σ.injective.eq_iff]
    ho (σ i) (σ j) (σ c) (σ.injective.ne hij) (mt (mem i j).mp hn) h

theorem pass_of_contacts (ha : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ U) (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hr : Rank.contactGraph Y q) (hv : Rank.ValidCounts q)
    (hp : Labels.Gap.Prices) (hb : Anchors.Local.BoxTests) (ho : OneGeometry Y) : Pass Y q :=
  fun strong => domain_of_contacts strong ha hs hu hc hr hv (short_gap ha hs hu hc hp) hb ho

theorem pass_of_map {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    {M : Map E F} {σ : Equiv.Perm Label}
    (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (ho : Ordered h.atlas Y)
    (ha : admissible Y) (hs : stationary Y) (hu : energy Y ≤ U)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hp : Labels.Gap.Prices) (hb : Anchors.Local.BoxTests)
    (hx : Maps.Realizes Y q σ) : Pass (Y ∘ σ) q :=
  have had : admissible (Y ∘ σ) := ⟨ha.1.comp σ.injective, fun _ => ha.2 _⟩
  have hst : stationary (Y ∘ σ) := fun i =>
    (Equiv.sum_comp σ (fun k => forceTerm (Y (σ i)) (Y k))).trans (hs (σ i))
  have he : energy (Y ∘ σ) = energy Y :=
    energy_congruent (show congruent (Y ∘ σ) Y from ⟨1,σ,fun _ => rfl⟩)
  pass_of_contacts had hst (he.trans_le hu) (fun _ _ e => hc _ _ (σ.injective.ne e)) hx
    (hx.counts h (h.regular hd K hr fac) hd) hp hb
    (one_permute (geometry_of_map h hd K hr fac ho hc) σ)


theorem labelled_geometry {s : Nat} (hy : Labels.realizes Y s) (ho : OneGeometry Y) :
    Anchors.oneGeometry Y s :=
  let σ := Labels.order.symm
  have ht (i j) : j ∈ neighbors (Y ∘ σ) i ↔ Labels.augmented s i j = true :=
    if h : i = j then by simp [h,mem_neighbors,Labels.augmented,Labels.no_loop]
    else by
      simpa [mem_neighbors,Ne.symm h,gram,σ,Labels.ip,show (0.33:ℝ)=33/100 by norm_num] using! hy i j h
  fun i j c hij hn hj =>
    have he : joint (Y ∘ σ) i j = {c} := Finset.ext fun k =>
      have h : k ∈ joint (Y ∘ σ) i j ↔ k ∈ Links.common s i j := by
        simp only [joint,mem_inter,ht,Links.common,Links.neighbors,List.mem_filter,
          List.mem_finRange,true_and]
      h.trans (by simp only [hj,List.mem_singleton,mem_singleton])
    one_permute ho σ i j c hij (fun h => Bool.false_ne_true (hn.symm.trans ((ht _ _).mp h))) he

/-- A single input in original labels also gives the later pilot domains. -/
theorem pilot_of_contacts {s : Nat} (ha : admissible Y) (hs : stationary Y)
    (hu : energy Y ≤ U) (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hp : Labels.Gap.Prices) (hb : Anchors.Local.BoxTests)
    (ho : OneGeometry Y) (hr : Labels.realizes Y s) : Pilot.Upper Y s :=
  have cc : Labels.capped Y :=
    fun _ _ hij => (hc _ _ (Labels.order.symm.injective.ne hij)).trans (by norm_num)
  have plain := Anchors.Local.ordinary_check hb.plain_sound ha hs hu
  have z := Anchors.no_common_of_checks ha hr plain (Anchors.Local.zero hb.zero_sound ha hs hu)
  have o := Anchors.one_common_of_checks ha hr plain (Anchors.Local.one hb.one_sound ha hs hu)
  Labels.pilot_upper ha hr cc hu (Labels.Gap.separation ha hs hr cc hu hp)
    (Anchors.zero_checked ha hs z) (Anchors.one_checked ha hs o) (labelled_geometry hr ho)

end T17.Screen5
#print axioms T17.Screen5.pass_of_map

#print axioms T17.Screen5.pilot_of_contacts
