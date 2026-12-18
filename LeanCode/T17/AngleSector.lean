import T17.AngleSecant

/-! Checked reduction of a three-gap arc to its support inequality. -/
namespace T17.Angle.Star
open Real
noncomputable section

structure Arc (p q u v α β γ : ℝ) : Prop where
  hp : range p
  hq : range q
  hu : range u
  hv : range v
  ha : 0 ≤ α
  hb : 0 ≤ β
  hc : 0 ≤ γ
  hpi : α+β+γ ≤ π
  pu : pair p u α ≤ 1000*((734 : Int) : ℝ)
  uv : pair u v β ≤ 1000*((734 : Int) : ℝ)
  vq : pair v q γ ≤ 1000*((734 : Int) : ℝ)
  pv : pair p v (α+β) ≤ 1000*((330 : Int) : ℝ)
  qu : pair q u (β+γ) ≤ 1000*((330 : Int) : ℝ)

theorem pair_swap (p q θ : ℝ) : pair p q θ = pair q p θ := by
  simp only [pair, mul_comm p q, mul_comm (rad p) (rad q)]

variable {p q u v α β γ : ℝ} {P Q U W : Cell} {t x y z h w : Int}

theorem Arc.left (g : Arc p q u v α β γ)
    (ip : Inside P p) (iq : Inside Q q) (iv : Inside W v)
    (ha : Ang P W 330 x) (hb : Ang W Q 734 y)
    (hz : Plus x y z) (ht : Final P Q z t) : pair p q (α+β+γ) ≤ t :=
  ht.angle g.hp g.hq ip iq (hz.angle ha.member hb.member (add_nonneg g.ha g.hb) g.hc g.hpi
    (ha.sound g.hp g.hv ip iv g.pv) (hb.sound g.hv g.hq iv iq g.vq))

theorem Arc.right (g : Arc p q u v α β γ)
    (ip : Inside P p) (iq : Inside Q q) (iu : Inside U u)
    (ha : Ang Q U 330 x) (hb : Ang U P 734 y)
    (hz : Plus x y z) (ht : Final P Q z t) : pair p q (α+β+γ) ≤ t :=
  have hs := hz.angle ha.member hb.member (add_nonneg g.hb g.hc) g.ha
    (show β+γ+α ≤ π by linarith only [g.hpi])
    (ha.sound g.hq g.hu iq iu g.qu)
    (hb.sound g.hu g.hp iu ip ((pair_swap _ _ _).trans_le g.pu))
  ht.angle g.hp g.hq ip iq (by rwa [show α+β+γ = β+γ+α by ring])

theorem Arc.three (g : Arc p q u v α β γ)
    (ip : Inside P p) (iq : Inside Q q) (iu : Inside U u) (iv : Inside W v)
    (ha : Ang P U 734 x) (hb : Ang U W 734 y) (hc : Ang W Q 734 z)
    (hd : Plus x y h) (he : Plus h z w) (ht : Final P Q w t) :
    pair p q (α+β+γ) ≤ t :=
  have hab := hd.angle ha.member hb.member g.ha g.hb
    (show α+β ≤ π by linarith only [g.hpi, g.hc])
    (ha.sound g.hp g.hu ip iu g.pu) (hb.sound g.hu g.hv iu iv g.uv)
  ht.angle g.hp g.hq ip iq (he.angle hd.1 hc.member (add_nonneg g.ha g.hb) g.hc g.hpi
    hab (hc.sound g.hv g.hq iv iq g.vq))

/-- All choices of the two intervening radial coordinates, including the split points. -/
theorem Sector.sound (g : Arc p q u v α β γ) (ip : Inside P p) (iq : Inside Q q) :
    ∀ s : Sector, ∀ U W, Inside U u → Inside W v → s.ok P Q t U W = true →
      pair p q (α+β+γ) ≤ t :=
  Sector.rec (motive := fun s => ∀ U W, Inside U u → Inside W v → s.ok P Q t U W = true →
    pair p q (α+β+γ) ≤ t)
    (fun m _ _ il ir _ _ iu iv ho =>
      let ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ho
      (iu.split m).elim (fun h => il _ _ h iv hl) (fun h => ir _ _ h iv hr))
    (fun m _ _ il ir _ _ iu iv ho =>
      let ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ho
      (iv.split m).elim (fun h => il _ _ iu h hl) (fun h => ir _ _ iu h hr))
    (fun _ _ _ _ _ _ iv ho =>
      let ⟨ha,hb,hz,ht⟩ := of_decide_eq_true ho
      g.left ip iq iv ha hb hz ht)
    (fun _ _ _ _ _ iu _ ho =>
      let ⟨ha,hb,hz,ht⟩ := of_decide_eq_true ho
      g.right ip iq iu ha hb hz ht)
    (fun _ _ _ _ _ _ _ iu iv ho =>
      let ⟨ha,hb,hc,hd,he,ht⟩ := of_decide_eq_true ho
      g.three ip iq iu iv ha hb hc hd he ht)

end
end T17.Angle.Star

