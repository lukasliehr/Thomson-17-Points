import T17.RankPrices
import T17.RankNatural

/-!
# Natural support query integration
Replace only the scalar support sum. The diagonal trace, upper and
lower inequalities, and product checks are identical to the block test.
-/
noncomputable section
namespace T17.Rank.Fast.Bin
open CAP Labels Matrix Finset
open scoped Matrix

def netPacked (r : Packed) (z : ℕ) : ℤ :=
  let tr := Rank.total fun i => raw r.Z i i
  (107881513663 + income r.graph z + 2^14 * tr - 17 * 2^37) * 2^11 - cost r

theorem netPacked_eq {r : Packed} {z : ℕ} (hZ : ∀ i j, raw r.Z i j = value z i j)
    (hv : ∀ i j, i < j → pairType r.graph i j < 70) :
    netPacked r z = (candidate r).margin := by
  rw [netPacked, income_eq hZ hv, ← Witness.net_eq]
  simp only [cost,T17.Packed.pairs,candidate,Witness.net,Packed.witness,Rank.total_eq,mul_zero,add_zero]

def quick (z : ℕ) (r : Packed) : Bool :=
  usable r.B && (usable r.Z && (usable r.Y && (sym r.Z &&
  (decide (0 < r.h) && (decide (0 ≤ r.threshold) && (productOK r &&
  (bot r && (topRow r && decide (0 < netPacked r z)))))))))

theorem quick_valid {z : ℕ} {r : Packed} (hc : quick z r = true)
    (hZ : ∀ i j, raw r.Z i j = value z i j)
    (hv : ∀ i j, i < j → pairType r.graph i j < 70) : (candidate r).Valid := by
  simp only [quick, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hb,hz,hy,hs,ht,hu,hm,hL,hD,hN⟩ := hc
  have he := symmetry_sound (sym_sound hs)
  have h1 := productOK_sound hm
  rw [product_eq hb hz, he.eq] at h1
  have h2 := low_sound ht hL
  have h3 := high_sound ht hD
  rw [product_eq hb hb] at h2
  rw [product_eq hy hb, ← h1] at h3
  exact ⟨he,ht,hu,h2,by
    simp only [upper,candidate,Packed.witness,zero_smul,add_zero]
    exact h3,by rwa [← netPacked_eq hZ hv]⟩

theorem quick_sound {z : ℕ} {r : Packed} (hc : quick z r = true)
    (hZ : ∀ i j, raw r.Z i j = value z i j) : Record.Eliminated r.graph := by
  intro Y ha hd hh
  have hv : ∀ i j, i < j → pairType r.graph i j < 70 := fun i j e => (hd i j e).1
  apply (candidate r).exclusion (quick_valid hc hZ hv) ha _ (r.picked hd)
  rw [show (candidate r).base = 107881513663 from rfl, Int.cast_ofNat]
  unfold Shares.histogram at hh
  linarith only [hh,Record.base_bound]

end T17.Rank.Fast.Bin

