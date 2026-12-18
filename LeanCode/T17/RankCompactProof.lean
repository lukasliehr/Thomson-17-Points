import T17.RankCompact

/-! Connect the three products of packed rows to the real rank argument. -/
noncomputable section
namespace T17.Rank.Fast.Packed
open Matrix Labels
open scoped Matrix

theorem valid {r : Packed} (hc : r.check = true) : r.witness.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hb,hz,hy,hs,ht,hu,hm,hL,hD,hN⟩ := hc
  have he := symmetry_sound hs
  have h1 : product r.B r.Z = raw r.Y :=
    Matrix.ext fun i j => eq_of_beq (allPairs_sound hm i j)
  rw [product_eq hb hz, he.eq] at h1
  have h2 := rowCheck_sound hL
  have h3 := rowCheck_sound hD
  rw [product_eq hb hb] at h2
  rw [product_eq hy hb, ← h1] at h3
  exact ⟨he,ht,hu,h2,by
    simp only [upper,witness,zero_smul,add_zero]
    exact h3,by rwa [← Witness.net_eq]⟩

theorem picked (r : Packed) {Y : Config} (h : Shares.legal Y (pairType r.graph)) :
    supports Y r.witness.realZ (fun i j => h3.price (pairType r.graph i j) (G Y i j))
      r.witness.support := fun i j hij =>
  let ⟨hv,hh,hd⟩ := h i j hij
  Curve.query_sound (raw r.Z i j) hv hh hd

theorem eliminated {r : Packed} (hc : r.check = true) : Record.Eliminated r.graph := by
  intro Y ha hd hh
  apply r.witness.exclusion (valid hc) ha _ (r.picked hd)
  rw [show r.witness.base = 107881513663 from rfl, Int.cast_ofNat]
  unfold Shares.histogram at hh
  linarith only [hh,Record.base_bound]

end T17.Rank.Fast.Packed

