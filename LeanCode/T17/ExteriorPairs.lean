import T17.ExteriorPairsA
import T17.ExteriorPairsB
import T17.ExteriorPairsC
import T17.ExteriorPairsD
import T17.ExteriorPairsE
import T17.ExteriorPairsF
import T17.ExteriorPairsG
import T17.ExteriorPairsH

namespace T17.Exterior.Minor

private theorem all17 (p : I → Prop)
    (h0 : p 0)
    (h1 : p 1)
    (h2 : p 2)
    (h3 : p 3)
    (h4 : p 4)
    (h5 : p 5)
    (h6 : p 6)
    (h7 : p 7)
    (h8 : p 8)
    (h9 : p 9)
    (h10 : p 10)
    (h11 : p 11)
    (h12 : p 12)
    (h13 : p 13)
    (h14 : p 14)
    (h15 : p 15)
    (h16 : p 16)
    (i : I) : p i := by
  fin_cases i <;> assumption

theorem row0 : ∀ j, ok 0 j = true :=
  all17 (fun j => ok 0 j = true)
    rfl pair_0_1 pair_0_2 pair_0_3 pair_0_4 pair_0_5 pair_0_6 pair_0_7 pair_0_8 pair_0_9 pair_0_10 pair_0_11 pair_0_12 pair_0_13 pair_0_14 pair_0_15 pair_0_16
theorem row1 : ∀ j, ok 1 j = true :=
  all17 (fun j => ok 1 j = true)
    rfl rfl pair_1_2 pair_1_3 pair_1_4 pair_1_5 pair_1_6 pair_1_7 pair_1_8 pair_1_9 pair_1_10 pair_1_11 pair_1_12 pair_1_13 pair_1_14 pair_1_15 pair_1_16
theorem row2 : ∀ j, ok 2 j = true :=
  all17 (fun j => ok 2 j = true)
    rfl rfl rfl pair_2_3 pair_2_4 pair_2_5 pair_2_6 pair_2_7 pair_2_8 pair_2_9 pair_2_10 pair_2_11 pair_2_12 pair_2_13 pair_2_14 pair_2_15 pair_2_16
theorem row3 : ∀ j, ok 3 j = true :=
  all17 (fun j => ok 3 j = true)
    rfl rfl rfl rfl pair_3_4 pair_3_5 pair_3_6 pair_3_7 pair_3_8 pair_3_9 pair_3_10 pair_3_11 pair_3_12 pair_3_13 pair_3_14 pair_3_15 pair_3_16
theorem row4 : ∀ j, ok 4 j = true :=
  all17 (fun j => ok 4 j = true)
    rfl rfl rfl rfl rfl pair_4_5 pair_4_6 pair_4_7 pair_4_8 pair_4_9 pair_4_10 pair_4_11 pair_4_12 pair_4_13 pair_4_14 pair_4_15 pair_4_16
theorem row5 : ∀ j, ok 5 j = true :=
  all17 (fun j => ok 5 j = true)
    rfl rfl rfl rfl rfl rfl pair_5_6 pair_5_7 pair_5_8 pair_5_9 pair_5_10 pair_5_11 pair_5_12 pair_5_13 pair_5_14 pair_5_15 pair_5_16
theorem row6 : ∀ j, ok 6 j = true :=
  all17 (fun j => ok 6 j = true)
    rfl rfl rfl rfl rfl rfl rfl pair_6_7 pair_6_8 pair_6_9 pair_6_10 pair_6_11 pair_6_12 pair_6_13 pair_6_14 pair_6_15 pair_6_16
theorem row7 : ∀ j, ok 7 j = true :=
  all17 (fun j => ok 7 j = true)
    rfl rfl rfl rfl rfl rfl rfl rfl pair_7_8 pair_7_9 pair_7_10 pair_7_11 pair_7_12 pair_7_13 pair_7_14 pair_7_15 pair_7_16
theorem row8 : ∀ j, ok 8 j = true :=
  all17 (fun j => ok 8 j = true)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl pair_8_9 pair_8_10 pair_8_11 pair_8_12 pair_8_13 pair_8_14 pair_8_15 pair_8_16
theorem row9 : ∀ j, ok 9 j = true :=
  all17 (fun j => ok 9 j = true)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl pair_9_10 pair_9_11 pair_9_12 pair_9_13 pair_9_14 pair_9_15 pair_9_16
theorem row10 : ∀ j, ok 10 j = true :=
  all17 (fun j => ok 10 j = true)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl pair_10_11 pair_10_12 pair_10_13 pair_10_14 pair_10_15 pair_10_16
theorem row11 : ∀ j, ok 11 j = true :=
  all17 (fun j => ok 11 j = true)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl pair_11_12 pair_11_13 pair_11_14 pair_11_15 pair_11_16
theorem row12 : ∀ j, ok 12 j = true :=
  all17 (fun j => ok 12 j = true)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl pair_12_13 pair_12_14 pair_12_15 pair_12_16
theorem row13 : ∀ j, ok 13 j = true :=
  all17 (fun j => ok 13 j = true)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl pair_13_14 pair_13_15 pair_13_16
theorem row14 : ∀ j, ok 14 j = true :=
  all17 (fun j => ok 14 j = true)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl pair_14_15 pair_14_16
theorem row15 : ∀ j, ok 15 j = true :=
  all17 (fun j => ok 15 j = true)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl pair_15_16
theorem row16 : ∀ j, ok 16 j = true :=
  all17 (fun j => ok 16 j = true)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem row_identities (i j : I) (h : i < j) : matchesRow i j = true :=
  have ht : ∀ i j : I, ok i j = true :=
    all17 (fun i => ∀ j, ok i j = true)
      row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11 row12 row13 row14 row15 row16
  by simpa only [ok, if_pos h] using ht i j

theorem pairs_verified : Raw.PairsOK := checked_pairs row_identities

end T17.Exterior.Minor
