import T17.DrawMap
import T17.DrawAngles

/-!
The derivative-free perturbation preserves every strict orientation of the
original sites. Thus a vertex between two rays in the chosen sector of the
auxiliary map lies on the corresponding closed shorter arc of the actual
azimuthal circle, even if the original pair is antipodal.
-/
noncomputable section
open T17.Drawing T17.Counts T17.Screen5 T17.Angle T17.Angle.Azimuth

namespace T17.Draw.Seed
variable {Y : Config} (s : Seed Y) (d : Degrees Y)

theorem next (i j : L) (h : Adj Y i j) :
    (s.contact d).atlas.turn i j = s.follow j i (back h) := by
  obtain ⟨a,ha,hb⟩ := head_surj h
  exact
    have ht : (s.contact d).atlas.turn (head a) (head (rev a)) =
        head (rev (s.step a)) := (s.contact d).recover a
    by rw [ha,hb] at ht; exact ht.trans (s.read ha hb _)

theorem along (hc : Crossing.Separated Y) {c : L} (φ : Chart Y c)
    {i j : L} (hi : Adj Y i c) (hj : Adj Y j c) (hne : i ≠ j)
    (ho : s.orient c j i) (h : (s.contact d).atlas.turn i c ≠ j) :
    ∃ k, Adj Y k c ∧ i ≠ k ∧ j ≠ k ∧
      delta (φ.angle i) (φ.angle k) + delta (φ.angle j) (φ.angle k) =
        delta (φ.angle i) (φ.angle j) := by
  rw [s.next d i c hi] at h
  exact
    let k := s.follow c i (back hi)
    have hk : Adj Y c k := s.follow_adj _
    have hand : s.orient c j k ∧ s.orient c k i :=
      s.inside (a := ⟨j,back hj⟩) (b := ⟨i,back hi⟩)
        (fun e => hne (congrArg Subtype.val e.symm))
        (fun e => h (congrArg Subtype.val e)) ho
    have hn : i ≠ k := fun he =>
      have hv : 0 < vol (s.Z c) (s.Z k) (s.Z i) := (s.orient_pos _ _ _).mp hand.2
      by rw [←he] at hv; linarith [vol_swap (s.Z c) (s.Z i) (s.Z i)]
    ⟨k,back hk,hn,h.symm,
      three_angles (φ.directed s (back hi) hk hn hand.2)
        (φ.directed s hk (back hj) h hand.1) (φ.directed s (back hi) (back hj) hne ho)
        (φ.cos_gap hc hi hj hne)⟩

theorem ordered (ha : admissible Y) (hc : Crossing.Separated Y) :
    Screen5.Ordered (s.contact d).atlas Y := by
  intro c
  exact
    let ⟨φ⟩ := mkChart ha hc c
    ⟨fun i j => delta (φ.angle i) (φ.angle j),
      fun i j _ _ _ => ⟨delta_nonneg _ _,delta_pi _ _,by
        simpa only [as_gram] using (φ.project i j).trans
          (prod_at_cos _ _ (cos_delta (φ.angle i) (φ.angle j)).symm)⟩,
      fun i j hi hj hn hij hji =>
        if ho : s.orient c j i then s.along d hc φ hi hj hn ho hij
        else
          have ho' : s.orient c i j := by
            rw [s.orient_swap (adj_ne (back hj)) (adj_ne (back hi)) hn.symm]
            simpa using ho
          let ⟨k,hk,hjk,hik,hg⟩ := s.along d hc φ hj hi hn.symm ho' hji
          ⟨k,hk,hik,hjk,(add_comm _ _).trans (hg.trans (delta_swap _ _))⟩⟩

end T17.Draw.Seed

namespace T17

theorem contact_ordered (Y : Config) (s : Survivor Y) :
    ∃ m : ContactMap Y, Screen5.Ordered m.contact.atlas Y :=
  let ⟨u⟩ := Draw.perturbed s.minimum.1 s.stat (s.ceiling.le.trans (by norm_num [U]))
  let d := Counts.valid_degrees (C05 s.minimum.1 s.stat s.cap) s.ceiling
  ⟨u.model d,u.ordered d s.minimum.1 s.cap⟩

end T17
