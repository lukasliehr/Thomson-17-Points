import T17.RankQuote

noncomputable section
namespace T17.Rank.Fast
open Matrix Labels
open scoped Matrix

def revenue (r : Packed) : Tuple :=
  allN fun i => allN (termN r.graph r.Z i)

def totalRevenue (r : Packed) : ℤ :=
  (107881513663 + signed (revenue r) + 2^14 * Rank.total (fun i => raw r.Z i i) -
     17 * 2^37) * 2^11 - cost r

theorem revenue_eq (r : Packed) : totalRevenue r = netMargin r := by
  simp only [totalRevenue, revenue, netMargin, allN_eq, termN_eq, Rank.total_eq]

def testN (r : Packed) : Bool :=
  usable r.B && (usable r.Z && (usable r.Y && (sym r.Z &&
  (decide (0 < r.h) && (decide (0 ≤ r.threshold) && (productOK r &&
  (bot r && (topRow r && decide (0 < totalRevenue r)))))))))

theorem validN {r : Packed} (hc : testN r = true) : (candidate r).Valid := by
  simp only [testN, Bool.and_eq_true, decide_eq_true_eq] at hc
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
    exact h3,by rwa [← netMargin_eq, ← revenue_eq]⟩

theorem rejectedN {r : Packed} (hc : testN r = true) : Record.Eliminated r.graph := by
  intro Y ha hd hh
  apply (candidate r).exclusion (validN hc) ha _ (r.picked hd)
  rw [show (candidate r).base = 107881513663 from rfl, Int.cast_ofNat]
  unfold Shares.histogram at hh
  linarith only [hh,Record.base_bound]

theorem discardN {r : List Packed} (h : CAP.Enum.allList testN r = true) :
    Discards (r.map Packed.graph) :=
  fun _ hq =>
    let ⟨w,hw,he⟩ := List.mem_map.mp hq
    he ▸ rejectedN ((CAP.Enum.allList_iff _ _).mp h w hw)

end T17.Rank.Fast

