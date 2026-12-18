import T17.OrdinaryFinite
import T17.OrdinarySign10B00
import T17.OrdinarySign10B01
import T17.OrdinarySign10B02
import T17.OrdinarySign10B03
import T17.OrdinarySign10B04
import T17.OrdinarySign10B05
import T17.OrdinarySign10B06
import T17.OrdinarySign10B07
import T17.OrdinarySign10B08
import T17.OrdinarySign10B09
import T17.OrdinarySign10B10
import T17.OrdinarySign10B11
import T17.OrdinarySign10B12
import T17.OrdinarySign10B13
import T17.OrdinarySign10B14
import T17.OrdinarySign10B15
import T17.OrdinarySign10B16
import T17.OrdinarySign10B17
import T17.OrdinarySign10B18
import T17.OrdinarySign10B19
import T17.OrdinarySign10B20
import T17.OrdinarySign10B21
import T17.OrdinarySign10B22
import T17.OrdinarySign10B23
import T17.LabelsTransfer10

namespace T17.Anchors.PlainProof

namespace Col10
def goal (i j k : Band) := ActiveSign (approx 10) (endpointWitness 10) i j k
private theorem at0_0 : ∀ k : Band, k ≤ 0 → goal 0 0 k :=
  upto0 (goal 0 0)
    (W100000.transfer W100000.sign)
private theorem at0 : ∀ j : Band, j ≤ 0 → ∀ k, k ≤ j → goal 0 j k :=
  upto0 (fun j => ∀ k, k ≤ j → goal 0 j k)
    at0_0
private theorem at1_0 : ∀ k : Band, k ≤ 0 → goal 1 0 k :=
  upto0 (goal 1 0)
    (W100100.transfer W100100.sign)
private theorem at1_1 : ∀ k : Band, k ≤ 1 → goal 1 1 k :=
  upto1 (goal 1 1)
    (W100110.transfer W100110.sign)
    (W100111.transfer W100111.sign)
private theorem at1 : ∀ j : Band, j ≤ 1 → ∀ k, k ≤ j → goal 1 j k :=
  upto1 (fun j => ∀ k, k ≤ j → goal 1 j k)
    at1_0 at1_1
private theorem at2_0 : ∀ k : Band, k ≤ 0 → goal 2 0 k :=
  upto0 (goal 2 0)
    (W100200.transfer W100200.sign)
private theorem at2_1 : ∀ k : Band, k ≤ 1 → goal 2 1 k :=
  upto1 (goal 2 1)
    (W100210.transfer W100210.sign)
    (W100211.transfer W100211.sign)
private theorem at2_2 : ∀ k : Band, k ≤ 2 → goal 2 2 k :=
  upto2 (goal 2 2)
    (W100220.transfer W100220.sign)
    (W100221.transfer W100221.sign)
    (W100222.transfer W100222.sign)
private theorem at2 : ∀ j : Band, j ≤ 2 → ∀ k, k ≤ j → goal 2 j k :=
  upto2 (fun j => ∀ k, k ≤ j → goal 2 j k)
    at2_0 at2_1 at2_2
private theorem at3_0 : ∀ k : Band, k ≤ 0 → goal 3 0 k :=
  upto0 (goal 3 0)
    (W100300.transfer W100300.sign)
private theorem at3_1 : ∀ k : Band, k ≤ 1 → goal 3 1 k :=
  upto1 (goal 3 1)
    (W100310.transfer W100310.sign)
    (W100311.transfer W100311.sign)
private theorem at3_2 : ∀ k : Band, k ≤ 2 → goal 3 2 k :=
  upto2 (goal 3 2)
    (W100320.transfer W100320.sign)
    (W100321.transfer W100321.sign)
    (W100322.transfer W100322.sign)
private theorem at3_3 : ∀ k : Band, k ≤ 3 → goal 3 3 k :=
  upto3 (goal 3 3)
    (W100330.transfer W100330.sign)
    (W100331.transfer W100331.sign)
    (W100332.transfer W100332.sign)
    (W100333.transfer W100333.sign)
private theorem at3 : ∀ j : Band, j ≤ 3 → ∀ k, k ≤ j → goal 3 j k :=
  upto3 (fun j => ∀ k, k ≤ j → goal 3 j k)
    at3_0 at3_1 at3_2 at3_3
private theorem at4_0 : ∀ k : Band, k ≤ 0 → goal 4 0 k :=
  upto0 (goal 4 0)
    (W100400.transfer W100400.sign)
private theorem at4_1 : ∀ k : Band, k ≤ 1 → goal 4 1 k :=
  upto1 (goal 4 1)
    (W100410.transfer W100410.sign)
    (W100411.transfer W100411.sign)
private theorem at4_2 : ∀ k : Band, k ≤ 2 → goal 4 2 k :=
  upto2 (goal 4 2)
    (W100420.transfer W100420.sign)
    (W100421.transfer W100421.sign)
    (W100422.transfer W100422.sign)
private theorem at4_3 : ∀ k : Band, k ≤ 3 → goal 4 3 k :=
  upto3 (goal 4 3)
    (W100430.transfer W100430.sign)
    (W100431.transfer W100431.sign)
    (W100432.transfer W100432.sign)
    (W100433.transfer W100433.sign)
private theorem at4_4 : ∀ k : Band, k ≤ 4 → goal 4 4 k :=
  upto4 (goal 4 4)
    (W100440.transfer W100440.sign)
    (W100441.transfer W100441.sign)
    (W100442.transfer W100442.sign)
    (W100443.transfer W100443.sign)
    (W100444.transfer W100444.sign)
private theorem at4 : ∀ j : Band, j ≤ 4 → ∀ k, k ≤ j → goal 4 j k :=
  upto4 (fun j => ∀ k, k ≤ j → goal 4 j k)
    at4_0 at4_1 at4_2 at4_3 at4_4
private theorem at5_0 : ∀ k : Band, k ≤ 0 → goal 5 0 k :=
  upto0 (goal 5 0)
    (W100500.transfer W100500.sign)
private theorem at5_1 : ∀ k : Band, k ≤ 1 → goal 5 1 k :=
  upto1 (goal 5 1)
    (W100510.transfer W100510.sign)
    (W100511.transfer W100511.sign)
private theorem at5_2 : ∀ k : Band, k ≤ 2 → goal 5 2 k :=
  upto2 (goal 5 2)
    (W100520.transfer W100520.sign)
    (W100521.transfer W100521.sign)
    (W100522.transfer W100522.sign)
private theorem at5_3 : ∀ k : Band, k ≤ 3 → goal 5 3 k :=
  upto3 (goal 5 3)
    (W100530.transfer W100530.sign)
    (W100531.transfer W100531.sign)
    (W100532.transfer W100532.sign)
    (W100533.transfer W100533.sign)
private theorem at5_4 : ∀ k : Band, k ≤ 4 → goal 5 4 k :=
  upto4 (goal 5 4)
    (W100540.transfer W100540.sign)
    (W100541.transfer W100541.sign)
    (W100542.transfer W100542.sign)
    (W100543.transfer W100543.sign)
    (W100544.transfer W100544.sign)
private theorem at5_5 : ∀ k : Band, k ≤ 5 → goal 5 5 k :=
  upto5 (goal 5 5)
    (W100550.transfer W100550.sign)
    (W100551.transfer W100551.sign)
    (W100552.transfer W100552.sign)
    (W100553.transfer W100553.sign)
    (W100554.transfer W100554.sign)
    (W100555.transfer W100555.sign)
private theorem at5 : ∀ j : Band, j ≤ 5 → ∀ k, k ≤ j → goal 5 j k :=
  upto5 (fun j => ∀ k, k ≤ j → goal 5 j k)
    at5_0 at5_1 at5_2 at5_3 at5_4 at5_5

theorem complete : AllFor 10 :=
  fun i j k hj hk =>
    upto5 (fun i => ∀ j, j ≤ i → ∀ k, k ≤ j → goal i j k)
      at0 at1 at2 at3 at4 at5 i ((by decide : ∀ c : Band, c ≤ 5) i) j hj k hk

end Col10
end T17.Anchors.PlainProof
