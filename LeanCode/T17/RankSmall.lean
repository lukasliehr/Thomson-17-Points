import T17.RankPriceCheck
import T17.MatrixExpand

/-! Verify compact rank records with direct natural support prices. -/
noncomputable section
namespace T17.Rank.Fast.Bin

def verify (s : Small) : Bool :=
  Small.faithful s.Z && s.withPacked (quick s.Z)

theorem eliminate {s : Small} (h : verify s = true) : Record.Eliminated s.graph :=
  let ⟨hf,hc⟩ := Bool.and_eq_true_iff.mp h
  have hev := (Small.withPacked_eq (quick s.Z) s).symm.trans hc
  quick_sound (r := s.toPacked) hev (fun i j => Small.expand_eq hf i j)

theorem discard {r : List Small} (h : CAP.Enum.allList verify r = true) :
    Discards (r.map Small.graph) :=
  fun _ hq =>
    let ⟨w,hw,he⟩ := List.mem_map.mp hq
    he ▸ eliminate ((CAP.Enum.allList_iff _ _).mp h w hw)

end T17.Rank.Fast.Bin

