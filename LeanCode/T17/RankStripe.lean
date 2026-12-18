import T17.RankStripeCheck

/-! A complete rank witness in two compact 32-bit input matrices,
using all three packed products and the sign-bit row charges. -/
noncomputable section
namespace T17.Rank.Fast.Stripe
open CAP Labels Matrix
open scoped Matrix

def check (z : ℕ) (r : Packed) :=
  fit r.B && (fit r.Z && (fit r.Y && (sym r.Z &&
    (decide (0 < r.h) && (decide (0 ≤ r.threshold) && (aligned r &&
    (low r && (high r &&
      Nat.blt (Bin.negative r.z r.threshold.toNat) (Bin.positive r.graph z)))))))))

theorem valid {z : ℕ} {r : Packed} (hc : check z r = true)
    (hZ : ∀ i j, raw r.Z i j = Bin.value z i j)
    (hv : ∀ i j, i < j → pairType r.graph i j < 70) : (candidate r).Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hb,hz,hy,hs,ht,hu,hm,hL,hD,hN⟩ := hc
  have he := symmetry_sound (sym_sound hs)
  have h1 := aligned_ground hb hz hy hm
  rw [product_eq (fit_low hb) (fit_low hz), he.eq] at h1
  have h2 := low_ground hb ht hL
  have h3 := high_ground hb hy ht hD
  rw [product_eq (fit_low hb) (fit_low hb)] at h2
  rw [product_eq (fit_low hy) (fit_low hb), ← h1] at h3
  exact ⟨he,ht,hu,h2,by
    simp only [upper,candidate,Packed.witness,zero_smul,add_zero]
    exact h3, (Bin.compare hZ hu hN).trans_eq (Bin.netPacked_eq hZ hv)⟩

theorem eliminate {z : ℕ} {r : Packed} (hc : check z r = true)
    (hZ : ∀ i j, raw r.Z i j = Bin.value z i j) : Record.Eliminated r.graph := by
  intro Y ha hd hh
  have hv : ∀ i j, i < j → pairType r.graph i j < 70 := fun i j e => (hd i j e).1
  apply (candidate r).exclusion (valid hc hZ hv) ha _ (r.picked hd)
  rw [show (candidate r).base = 107881513663 from rfl, Int.cast_ofNat]
  unfold Shares.histogram at hh
  linarith only [hh,Record.base_bound]

def wire (s : Small) :=
  Nat.blt s.Z (Nat.shiftLeft 1 9248) && s.withPacked (check s.Z)

set_option exponentiation.threshold 10000 in
theorem wire_sound {s : Small} (h : wire s = true) : Record.Eliminated s.graph :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have haf := Small.faith ((Nat.blt_eq.mp h1).trans_eq (Nat.one_shiftLeft 9248))
  have hp := (Small.withPacked_eq (check s.Z) s).symm.trans h2
  have he : ∀ i j, raw s.toPacked.Z i j = Bin.value s.Z i j := Small.expand_eq haf
  eliminate hp he

theorem discard {r : List Small} (h : CAP.Enum.allList wire r = true) :
    Discards (r.map Small.graph) :=
  fun _ hq =>
    let ⟨w,hw,he⟩ := List.mem_map.mp hq
    he ▸ wire_sound ((CAP.Enum.allList_iff _ _).mp h w hw)

end T17.Rank.Fast.Stripe
#print axioms T17.Rank.Fast.Stripe.discard

