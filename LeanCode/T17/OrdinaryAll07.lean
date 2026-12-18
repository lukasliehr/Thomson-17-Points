import T17.OrdinaryFinite
import T17.OrdinarySign07B00
import T17.OrdinarySign07B01
import T17.OrdinarySign07B02
import T17.OrdinarySign07B03
import T17.OrdinarySign07B04
import T17.OrdinarySign07B05
import T17.OrdinarySign07B06
import T17.OrdinarySign07B07
import T17.LabelsTransfer07

namespace T17.Anchors.PlainProof

namespace Col07
def goal (i j k : Band) := ActiveSign (approx 7) (endpointWitness 7) i j k
private theorem at0_0 : ∀ k : Band, k ≤ 0 → goal 0 0 k :=
  upto0 (goal 0 0)
    (W070000.transfer W070000.sign)
private theorem at0 : ∀ j : Band, j ≤ 0 → ∀ k, k ≤ j → goal 0 j k :=
  upto0 (fun j => ∀ k, k ≤ j → goal 0 j k)
    at0_0
private theorem at1_0 : ∀ k : Band, k ≤ 0 → goal 1 0 k :=
  upto0 (goal 1 0)
    (W070100.transfer W070100.sign)
private theorem at1_1 : ∀ k : Band, k ≤ 1 → goal 1 1 k :=
  upto1 (goal 1 1)
    (W070110.transfer W070110.sign)
    (W070111.transfer W070111.sign)
private theorem at1 : ∀ j : Band, j ≤ 1 → ∀ k, k ≤ j → goal 1 j k :=
  upto1 (fun j => ∀ k, k ≤ j → goal 1 j k)
    at1_0 at1_1
private theorem at2_0 : ∀ k : Band, k ≤ 0 → goal 2 0 k :=
  upto0 (goal 2 0)
    (W070200.transfer W070200.sign)
private theorem at2_1 : ∀ k : Band, k ≤ 1 → goal 2 1 k :=
  upto1 (goal 2 1)
    (W070210.transfer W070210.sign)
    (W070211.transfer W070211.sign)
private theorem at2_2 : ∀ k : Band, k ≤ 2 → goal 2 2 k :=
  upto2 (goal 2 2)
    (W070220.transfer W070220.sign)
    (W070221.transfer W070221.sign)
    (W070222.transfer W070222.sign)
private theorem at2 : ∀ j : Band, j ≤ 2 → ∀ k, k ≤ j → goal 2 j k :=
  upto2 (fun j => ∀ k, k ≤ j → goal 2 j k)
    at2_0 at2_1 at2_2
private theorem at3_0 : ∀ k : Band, k ≤ 0 → goal 3 0 k :=
  upto0 (goal 3 0)
    (W070300.transfer W070300.sign)
private theorem at3_1 : ∀ k : Band, k ≤ 1 → goal 3 1 k :=
  upto1 (goal 3 1)
    (W070310.transfer W070310.sign)
    (W070311.transfer W070311.sign)
private theorem at3_2 : ∀ k : Band, k ≤ 2 → goal 3 2 k :=
  upto2 (goal 3 2)
    (W070320.transfer W070320.sign)
    (W070321.transfer W070321.sign)
    (W070322.transfer W070322.sign)
private theorem at3_3 : ∀ k : Band, k ≤ 3 → goal 3 3 k :=
  upto3 (goal 3 3)
    (W070330.transfer W070330.sign)
    (W070331.transfer W070331.sign)
    (W070332.transfer W070332.sign)
    (W070333.transfer W070333.sign)
private theorem at3 : ∀ j : Band, j ≤ 3 → ∀ k, k ≤ j → goal 3 j k :=
  upto3 (fun j => ∀ k, k ≤ j → goal 3 j k)
    at3_0 at3_1 at3_2 at3_3
private theorem at4_0 : ∀ k : Band, k ≤ 0 → goal 4 0 k :=
  upto0 (goal 4 0)
    (W070400.transfer W070400.sign)
private theorem at4_1 : ∀ k : Band, k ≤ 1 → goal 4 1 k :=
  upto1 (goal 4 1)
    (W070410.transfer W070410.sign)
    (W070411.transfer W070411.sign)
private theorem at4_2 : ∀ k : Band, k ≤ 2 → goal 4 2 k :=
  upto2 (goal 4 2)
    (W070420.transfer W070420.sign)
    (W070421.transfer W070421.sign)
    (W070422.transfer W070422.sign)
private theorem at4_3 : ∀ k : Band, k ≤ 3 → goal 4 3 k :=
  upto3 (goal 4 3)
    (W070430.transfer W070430.sign)
    (W070431.transfer W070431.sign)
    (W070432.transfer W070432.sign)
    (W070433.transfer W070433.sign)
private theorem at4_4 : ∀ k : Band, k ≤ 4 → goal 4 4 k :=
  upto4 (goal 4 4)
    (W070440.transfer W070440.sign)
    (W070441.transfer W070441.sign)
    (W070442.transfer W070442.sign)
    (W070443.transfer W070443.sign)
    (W070444.transfer W070444.sign)
private theorem at4 : ∀ j : Band, j ≤ 4 → ∀ k, k ≤ j → goal 4 j k :=
  upto4 (fun j => ∀ k, k ≤ j → goal 4 j k)
    at4_0 at4_1 at4_2 at4_3 at4_4
private theorem at5_0 : ∀ k : Band, k ≤ 0 → goal 5 0 k :=
  upto0 (goal 5 0)
    (W070500.transfer W070500.sign)
private theorem at5_1 : ∀ k : Band, k ≤ 1 → goal 5 1 k :=
  upto1 (goal 5 1)
    (W070510.transfer W070510.sign)
    (W070511.transfer W070511.sign)
private theorem at5_2 : ∀ k : Band, k ≤ 2 → goal 5 2 k :=
  upto2 (goal 5 2)
    (W070520.transfer W070520.sign)
    (W070521.transfer W070521.sign)
    (W070522.transfer W070522.sign)
private theorem at5_3 : ∀ k : Band, k ≤ 3 → goal 5 3 k :=
  upto3 (goal 5 3)
    (W070530.transfer W070530.sign)
    (W070531.transfer W070531.sign)
    (W070532.transfer W070532.sign)
    (W070533.transfer W070533.sign)
private theorem at5_4 : ∀ k : Band, k ≤ 4 → goal 5 4 k :=
  upto4 (goal 5 4)
    (W070540.transfer W070540.sign)
    (W070541.transfer W070541.sign)
    (W070542.transfer W070542.sign)
    (W070543.transfer W070543.sign)
    (W070544.transfer W070544.sign)
private theorem at5_5 : ∀ k : Band, k ≤ 5 → goal 5 5 k :=
  upto5 (goal 5 5)
    (W070550.transfer W070550.sign)
    (W070551.transfer W070551.sign)
    (W070552.transfer W070552.sign)
    (W070553.transfer W070553.sign)
    (W070554.transfer W070554.sign)
    (W070555.transfer W070555.sign)
private theorem at5 : ∀ j : Band, j ≤ 5 → ∀ k, k ≤ j → goal 5 j k :=
  upto5 (fun j => ∀ k, k ≤ j → goal 5 j k)
    at5_0 at5_1 at5_2 at5_3 at5_4 at5_5

theorem complete : AllFor 7 :=
  fun i j k hj hk =>
    upto5 (fun i => ∀ j, j ≤ i → ∀ k, k ≤ j → goal i j k)
      at0 at1 at2 at3 at4 at5 i ((by decide : ∀ c : Band, c ≤ 5) i) j hj k hk

end Col07
end T17.Anchors.PlainProof
