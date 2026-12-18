import T17.RankSampleLines
import T17.RankHistogram

/-!
# An actual rank exclusion, deficit zero, graph index 10
The numerical rank conditions and all 136 polynomial supports of this
record are proved. The remaining inputs are the shared triple inequality
and membership of the Gram entries in their graph's ranges.
-/
noncomputable section
namespace T17.Rank
open T17.Packed (pairs)

def fits (q : ℕ) (Y : Config) : Prop :=
  ∀ i j, i < j → Poly.domain (pairType q i j) (G Y i j)

theorem rank_exclusion {q : ℕ} {s : Shares} {w : Witness} {l : List Poly.Test}
    (hv : w.Valid) (hl : lineChecks q s w l = true)
    (hb : supportUnit * w.base ≤ 100 * (((s.base : ℝ) + 136 * Shares.loss)/2^49))
    {Y : Config} (hy : admissible Y) (hd : fits q Y)
    (hh : s.histogram Y (pairType q)) : U < energy Y :=
  w.exclusion hv hy (p := fun i j => s.price (pairType q i j) (G Y i j))
    (by unfold Shares.histogram at hh; linarith only [hb,hh]) (lineChecks_sound hl hd)

theorem rank0_10 {Y : Config} (hy : admissible Y) (hd : fits graph0_10 Y)
    (hh : h3.histogram Y (pairType graph0_10)) : U < energy Y :=
  rank_exclusion valid0_10 lines0_10_valid
    (by norm_num [supportUnit, witness0_10, proposal, h3, Shares.loss]) hy hd hh

end T17.Rank

