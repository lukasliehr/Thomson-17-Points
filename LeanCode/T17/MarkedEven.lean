import T17.MarkedExact
import T17.MarkedTarget

/-! Recover the mixed polynomial inequality on all eight zero-common
bands, including both of the interpolation endpoints. -/
noncomputable section
namespace T17.Anchors.MarkCode
open Real T17.Anchors.Local T17.Anchors.PlainProof T17.Labels.Many T17.Separation

structure Covers (p : ℤ × ℤ) (i : Case) : Prop where
  below : small i = true
  fst : (endpointWitness (firstID i)).endpoint = p.1
  snd : (endpointWitness (nextID i)).endpoint = p.2
  lo : lowT i = p.1*10
  hi : highT i = p.2*10

instance (p : ℤ × ℤ) (i : Case) : Decidable (Covers p i) :=
  decidable_of_iff (small i = true ∧ (endpointWitness (firstID i)).endpoint = p.1 ∧
    (endpointWitness (nextID i)).endpoint = p.2 ∧ lowT i = p.1*10 ∧ highT i = p.2*10)
      ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩, fun h => ⟨h.below,h.fst,h.snd,h.lo,h.hi⟩⟩

theorem listed : ∀ p ∈ bands, ∃ i : Case, Covers p i := by decide +kernel

theorem endpoint_mem (n : Fin 11) : endpointWitness n ∈ witnesses :=
  have hn : n.val < witnesses.length := n.isLt
  have h : endpointWitness n = witnesses[n.val] := by
    simp only [endpointWitness,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn, Option.getD_some]
  h.symm ▸ List.getElem_mem hn

theorem for_band {n : Fin 11} {e : ℤ} (h : (endpointWitness n).endpoint = e)
    (he : e ∈ endpoints) : data he = endpointWitness n :=
  witness_unique (data_spec he).1 (endpoint_mem n) ((data_spec he).2.trans h.symm)

theorem at25 : data oneAt = endpointWitness 10 := for_band (n := 10) (e := 25) rfl oneAt

variable {i : Case} {j k : Band} {t r s x y z : ℝ} {p : ℤ × ℤ}

theorem Covers.left (h : Covers p i) : (lowT i:ℝ)/1000 = atHundred p.1 := by
  rw [h.lo,atHundred,Int.cast_mul,Int.cast_ofNat]
  ring

theorem Covers.right (h : Covers p i) : (highT i:ℝ)/1000 = atHundred p.2 := by
  rw [h.hi,atHundred,Int.cast_mul,Int.cast_ofNat]
  ring

theorem raw_domain (c : Covers p i) (g : Box z x y)
    (hl : atHundred p.1 ≤ pairT z) (hh : pairT z ≤ atHundred p.2)
    (hx : pairT x ≤ 33/100) : Domain i (pairT z) (pairT x) (pairT y) :=
  have e : unique i = false := by
    have h := c.below
    simp only [unique,small,decide_eq_true_eq,Bool.eq_false_iff] at h ⊢
    exact fun he => (show i.val ≠ 9 by omega) (eq_of_beq he)
  have hr := (chord_raw g.2.1).2.2.2
  have hs := (chord_raw g.2.2.1).2.2.2
  have low : (leftR i : ℝ)/10^10 = -1 := by norm_num [leftR,e]
  have high : (rightR i : ℝ)/10^10 = 33/100 := by norm_num [rightR,e]
  ⟨c.left.trans_le hl, hh.trans_eq c.right.symm, low.trans_le hr.1, hx.trans_eq high.symm,
    low.trans_le hs.1, hs.2,g.2.2.2⟩

theorem even_sign (all : AllSigns) (g : Geom i j k t r s) (hi : small i = true) :
    0 ≤ ((highT i:ℝ)/1000-t) * exactP (endpointWitness (firstID i)) t r s +
      (t-(lowT i:ℝ)/1000) * exactP (endpointWitness (nextID i)) t r s :=
  have h : 0 ≤ blend i j k t r s := by
    simpa only [test,hi,if_true] using all i j k g.hx g.hy false (by simp) t r s g
  h.trans (add_le_add (mul_le_mul_of_nonneg_left g.front.weaken (sub_nonneg.mpr g.ht.2))
    (mul_le_mul_of_nonneg_left g.back.weaken (sub_nonneg.mpr g.ht.1)))

theorem even_mark (all : AllSigns) : EvenMarked :=
  fun p hp x y z g hl hh hx =>
    let ⟨i,c⟩ := listed p hp
    let ⟨j,k,h⟩ := (raw_domain c g hl hh hx).cell
    have he := even_sign all h c.below
    have hc : 0 ≤ (x*y*z)^3 := pow_nonneg (mul_nonneg (mul_nonneg (chord_raw g.2.1).1.le
      (chord_raw g.2.2.1).1.le) (chord_raw g.1).1.le) _
    by
      rw [Mixed,for_band c.fst,for_band c.snd,transfer_zero _ g,transfer_zero _ g,
        ← c.left,← c.right]
      exact (mul_nonneg hc he).trans_eq (by ring)

end T17.Anchors.MarkCode
