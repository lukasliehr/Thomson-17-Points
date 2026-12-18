import T17.RankFast

/-! Soundness of the fast rank test. -/
noncomputable section
namespace T17.Rank.Fast
open Matrix Labels
open scoped Matrix

theorem valid_fast {r : Packed} (hc : ok r = true) : (candidate r).Valid := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hb,hz,hy,hs,ht,hu,hm,hL,hD,hN⟩ := hc
  have he := symmetry_sound (sym_sound hs)
  have h1 : product r.B r.Z = raw r.Y :=
    Matrix.ext fun i j => eq_of_beq (allPairs_sound hm i j)
  rw [product_eq hb hz, he.eq] at h1
  have h2 := low_sound ht hL
  have h3 := high_sound ht hD
  rw [product_eq hb hb] at h2
  rw [product_eq hy hb, ← h1] at h3
  exact ⟨he,ht,hu,h2,by
    simp only [upper,candidate,Packed.witness,zero_smul,add_zero]
    exact h3,by rwa [← netMargin_eq]⟩

theorem eliminated_fast {r : Packed} (hc : ok r = true) : Record.Eliminated r.graph := by
  intro Y ha hd hh
  apply (candidate r).exclusion (valid_fast hc) ha _ (r.picked hd)
  rw [show (candidate r).base = 107881513663 from rfl, Int.cast_ofNat]
  unfold Shares.histogram at hh
  linarith only [hh,Record.base_bound]

end T17.Rank.Fast

