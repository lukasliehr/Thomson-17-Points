import T17.LabelsSymmetry

namespace T17.Anchors.Local
open T17.Labels.Many Separation
noncomputable section

structure Ordered : Prop where
  ordinary : ∀ w ∈ witnesses, ∀ x y z, Box x y z → x ≤ y → y ≤ z → 0 ≤ plain w x y z
  zero : ∀ p, ∀ hp : p ∈ bands, ∀ x y z, Box z x y →
    atHundred p.1 ≤ pairT z → pairT z ≤ atHundred p.2 → pairT x ≤ 33/100 →
    Both (Mixed numerator hp x y z) (Mixed oddPart hp x y z)
      (Δ (pairT z) (pairT x) (pairT y)) false
  one : ∀ x y z, ∀ h : Bool, Box z x y →
    25/100 ≤ pairT z → pairT z ≤ 295/1000 →
    (if h then 33/100 ≤ pairT x ∧ 33/100 ≤ pairT y else pairT x ≤ 33/100) →
    Both (numeratorOne x y z h) (oddPartOne x y z)
      (Δ (pairT z) (pairT x) (pairT y)) h

theorem Ordered.insert {x y z : ℝ} (h : Ordered) {w : Witness} (hw : w ∈ witnesses)
    (hb : Box x y z) (hxy : x ≤ y) : 0 ≤ plain w x y z :=
  (le_total y z).elim (h.ordinary _ hw _ _ _ hb hxy) fun hzy =>
    (le_total x z).elim
      (fun hxz => (h.ordinary _ hw _ _ _ (box23 hb) hxz hzy).trans_eq (plain_swap23 _ _ _ _))
      (fun hzx => (h.ordinary _ hw _ _ _ (box12 (box23 hb)) hzx hxy).trans_eq
        ((plain_swap12 _ _ _ _).trans (plain_swap23 _ _ _ _)))

theorem Ordered.unordered (h : Ordered) : BoxTests where
  ordinary _ hw x y _ hb :=
    (le_total x y).elim (h.insert hw hb)
      (fun hxy => (h.insert hw (box12 hb) hxy).trans_eq (plain_swap12 _ _ _ _))
  zero _ hp x y z hb hl hu hn :=
    hn.elim (h.zero _ hp x y z hb hl hu)
      (fun hy => by
        simpa only [Mixed,numerator_swap _ x y z,odd_swap _ x y z,
          det_swap23 (pairT z) (pairT x) (pairT y)] using
          h.zero _ hp y x z (box23 hb) hl hu hy)
  one x y z f hb hl hu hn :=
    if hf : f = true then
      h.one x y z f hb hl hu (by simpa only [hf, if_true] using hn)
    else
      have hne : pairT x ≤ 33/100 ∨ pairT y ≤ 33/100 := by
        simpa only [if_neg hf] using hn
      hne.elim (fun hx => h.one x y z f hb hl hu (by simpa only [if_neg hf] using hx))
        (fun hy => by
          simpa only [numeratorOne_swap x y z, oddOne_swap x y z,
            det_swap23 (pairT z) (pairT x) (pairT y)] using
            h.one y x z f (box23 hb) hl hu (by simpa only [if_neg hf] using hy))

end
end T17.Anchors.Local

