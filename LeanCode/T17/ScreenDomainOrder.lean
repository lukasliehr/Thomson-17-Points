import T17.ScreenDomainAnchor
import T17.MapStart

/-! A11 in the original label order. The only angular-order premise is
the one required by the contact drawing, before graph identification. -/
noncomputable section
namespace T17.Screen5
open Drawing Counts
open scoped RealInnerProductSpace

def Reads (A : Atlas) (Y : Config) : Prop := ∀ i j, A.edge i j ↔ j ∈ neighbors Y i
/-- The composition cancels the order.symm built into Labels.ip. -/
def Ordered (A : Atlas) (Y : Config) : Prop := Labels.angularOrder A (Y ∘ Labels.order)

theorem as_gram (Y : Config) (i j : Label) :
    Labels.ip (Y ∘ Labels.order) i j = gram Y i j := by
  simp [Labels.ip,gram]

variable {A : Atlas} {Y : Config} {i j c : Label}

private theorem ordered_pair (hd : A.Regular) (hr : Reads A Y) (ho : Ordered A Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734)
    (hne : i ≠ j) (hn : ¬A.edge i j) (hi : A.edge i c) (hj : A.edge j c)
    (h : ∀ u, A.edge i u → A.edge j u → u = c) (hp : gram Y i c ≤ gram Y j c) :
    gram Y i j < 295/1000 ∧
    (25/100 ≤ gram Y i j → gram Y i j + 1.172 < gram Y i c + gram Y j c) :=
  have h₁ := Labels.no_turn hd h hn hi
  have h₂ := Labels.no_turn hd (fun u a b => h u b a) (fun e => hn (hd.rev e)) hj
  have cap (i j) (h : i ≠ j) : gram Y i j ≤ Angle.b := (hc _ _ h).trans (by norm_num [Angle.b])
  have edge (i j) (h : A.edge i j) : gram Y i j ∈ Set.Icc Angle.a Angle.b :=
    ⟨(show Angle.a ≤ 0.33 by norm_num [Angle.a]).trans (mem_neighbors.mp ((hr _ _).mp h)).2,
      cap i j (hd.ne h)⟩
  have miss (i j) (h : i ≠ j) (he : ¬ A.edge i j) : gram Y i j ≤ Angle.a :=
    (le_of_not_ge fun p => he ((hr _ _).mpr (mem_neighbors.mpr ⟨h.symm,p⟩))).trans
      (by norm_num [Angle.a])
  let ⟨gap,hdist,harc⟩ := ho c
  let ⟨u,hu,hiu,hju,hadd⟩ := harc i j hi hj hne h₁ h₂
  have product (i j) (a : A.edge i c) (b : A.edge j c) (ne : i ≠ j) :
      gram Y i j = Angle.prodAt (gram Y i c) (gram Y j c) (gap i j) := by
    simpa only [as_gram] using (hdist i j a b ne).2.2
  have hix := product i u hi hu hiu
  have hjx := product j u hj hu hju
  have ht : gram Y i j = Angle.prodAt (gram Y i c) (gram Y j c) (gap i u + gap j u) :=
    hadd.symm ▸ product i j hi hj hne
  have hm : ¬ A.edge i u ∨ ¬ A.edge j u :=
    or_iff_not_imp_left.mpr fun a b => hd.ne hu (h u (not_not.mp a) b)
  have hk := Angle.one_common_of_gaps (edge _ _ hi) (edge _ _ hj) (edge _ _ hu) hp
    (hdist _ _ hi hu hiu).1 (hdist _ _ hj hu hju).1 (hadd.le.trans (hdist _ _ hi hj hne).2.1)
    (hix.ge.trans (cap i u hiu)) (hjx.ge.trans (cap j u hju))
    (hm.imp (fun a => hix.ge.trans (miss i u hiu a)) (fun b => hjx.ge.trans (miss j u hju b))) ht
  ⟨hk.1,fun hz => by linarith only [hk.2 ((by norm_num : (1:ℝ)/4 ≤ 25/100).trans hz)]⟩

theorem geometry_of_order (hd : A.Regular) (hr : Reads A Y) (ho : Ordered A Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) : OneGeometry Y :=
  fun i j c hne hn hm =>
    have he : ¬ A.edge i j := fun e => hn ((hr _ _).mp e)
    have hp := Finset.mem_inter.mp (show c ∈ joint Y i j from hm.symm ▸ Finset.mem_singleton_self c)
    have hi := (hr i c).mpr hp.1
    have hj := (hr j c).mpr hp.2
    have hu (u) (a : A.edge i u) (b : A.edge j u) : u = c :=
      have h₀ : u ∈ joint Y i j := Finset.mem_inter.mpr ⟨(hr _ _).mp a,(hr _ _).mp b⟩
      Finset.mem_singleton.mp (hm ▸ h₀)
    (le_total (gram Y i c) (gram Y j c)).elim
      (ordered_pair hd hr ho hc hne he hi hj hu)
      (fun hji => by
        simpa only [show gram Y j i = gram Y i j from real_inner_comm _ _,
          add_comm (gram Y j c) (gram Y i c)] using
          ordered_pair hd hr ho hc hne.symm (fun e => he (hd.rev e)) hj hi
            (fun u a b => hu u b a) hji)

theorem geometry_of_map {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    {M : Map E F} (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (ho : Ordered h.atlas Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) : OneGeometry Y :=
  geometry_of_order (h.regular hd K hr fac) (fun _ _ => Iff.rfl) ho hc

end T17.Screen5

#print axioms T17.Screen5.geometry_of_map
