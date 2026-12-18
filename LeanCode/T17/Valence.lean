import T17.ValenceDomains
import T17.ValenceLow0
import T17.ValenceLow1
import T17.ValenceLow2
import T17.ValenceLow3
import T17.ValenceHigh0
import T17.ValenceHigh1
import T17.ValenceHigh2
import T17.ValenceHigh3

/-! C05 in the labels and energy convention of the main theorem. -/
noncomputable section
namespace T17

namespace Valence

theorem low_valid : low.Valid :=
  combine low low_proper low_tie Curves.lowInverse_ok low_radial
    low0_checked low1_checked low2_checked low3_checked

theorem high_valid : high.Valid :=
  combine high high_proper high_tie Curves.highInverse_ok high_radial
    high0_checked high1_checked high2_checked high3_checked

end Valence

open Valence

theorem C05 {Y : Config} (ha : admissible Y) (hs : stationary Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) : Counts.PoleTests Y where
  low o A ho hd ht :=
    let h := Valence.conj Y (order o A)
    let ha' := admissible_congruent h ha
    let hc' := cap_sorted hc o A
    low_eq.symm.trans_le
      ((low.energy_le (sortY Y o A) low_valid Data.low_balance ha'
        (stationarity hs (order o A)) (low_domain ha' hc' (low_sort ho hd ht)) hc').trans_eq
          (energy_congruent h))
  high o A ho hd ht :=
    let h := Valence.conj Y (order o A)
    let ha' := admissible_congruent h ha
    let hc' := cap_sorted hc o A
    high_eq.symm.trans_le
      ((high.energy_le (sortY Y o A) high_valid Data.high_balance ha'
        (stationarity hs (order o A)) (high_domain ha' hc' (high_sort ho hd ht)) hc').trans_eq
          (energy_congruent h))

end T17

