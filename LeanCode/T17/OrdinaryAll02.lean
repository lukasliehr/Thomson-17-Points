import T17.OrdinaryFinite
import T17.OrdinarySign02B00
import T17.OrdinarySign02B01
import T17.OrdinarySign02B02
import T17.OrdinarySign02B03
import T17.OrdinarySign02B04
import T17.OrdinarySign02B05
import T17.OrdinarySign02B06
import T17.OrdinarySign02B07
import T17.OrdinarySign02B08
import T17.LabelsTransfer02

namespace T17.Anchors.PlainProof

namespace Col02
def goal (i j k : Band) := ActiveSign (approx 2) (endpointWitness 2) i j k
private theorem at0_0 : ∀ k : Band, k ≤ 0 → goal 0 0 k :=
  upto0 (goal 0 0)
    (W020000.transfer W020000.sign)
private theorem at0 : ∀ j : Band, j ≤ 0 → ∀ k, k ≤ j → goal 0 j k :=
  upto0 (fun j => ∀ k, k ≤ j → goal 0 j k)
    at0_0
private theorem at1_0 : ∀ k : Band, k ≤ 0 → goal 1 0 k :=
  upto0 (goal 1 0)
    (W020100.transfer W020100.sign)
private theorem at1_1 : ∀ k : Band, k ≤ 1 → goal 1 1 k :=
  upto1 (goal 1 1)
    (W020110.transfer W020110.sign)
    (W020111.transfer W020111.sign)
private theorem at1 : ∀ j : Band, j ≤ 1 → ∀ k, k ≤ j → goal 1 j k :=
  upto1 (fun j => ∀ k, k ≤ j → goal 1 j k)
    at1_0 at1_1
private theorem at2_0 : ∀ k : Band, k ≤ 0 → goal 2 0 k :=
  upto0 (goal 2 0)
    (W020200.transfer W020200.sign)
private theorem at2_1 : ∀ k : Band, k ≤ 1 → goal 2 1 k :=
  upto1 (goal 2 1)
    (W020210.transfer W020210.sign)
    (W020211.transfer W020211.sign)
private theorem at2_2 : ∀ k : Band, k ≤ 2 → goal 2 2 k :=
  upto2 (goal 2 2)
    (W020220.transfer W020220.sign)
    (W020221.transfer W020221.sign)
    (W020222.transfer W020222.sign)
private theorem at2 : ∀ j : Band, j ≤ 2 → ∀ k, k ≤ j → goal 2 j k :=
  upto2 (fun j => ∀ k, k ≤ j → goal 2 j k)
    at2_0 at2_1 at2_2
private theorem at3_0 : ∀ k : Band, k ≤ 0 → goal 3 0 k :=
  upto0 (goal 3 0)
    (W020300.transfer W020300.sign)
private theorem at3_1 : ∀ k : Band, k ≤ 1 → goal 3 1 k :=
  upto1 (goal 3 1)
    (W020310.transfer W020310.sign)
    (W020311.transfer W020311.sign)
private theorem at3_2 : ∀ k : Band, k ≤ 2 → goal 3 2 k :=
  upto2 (goal 3 2)
    (W020320.transfer W020320.sign)
    (W020321.transfer W020321.sign)
    (W020322.transfer W020322.sign)
private theorem at3_3 : ∀ k : Band, k ≤ 3 → goal 3 3 k :=
  upto3 (goal 3 3)
    (W020330.transfer W020330.sign)
    (W020331.transfer W020331.sign)
    (W020332.transfer W020332.sign)
    (W020333.transfer W020333.sign)
private theorem at3 : ∀ j : Band, j ≤ 3 → ∀ k, k ≤ j → goal 3 j k :=
  upto3 (fun j => ∀ k, k ≤ j → goal 3 j k)
    at3_0 at3_1 at3_2 at3_3
private theorem at4_0 : ∀ k : Band, k ≤ 0 → goal 4 0 k :=
  upto0 (goal 4 0)
    (W020400.transfer W020400.sign)
private theorem at4_1 : ∀ k : Band, k ≤ 1 → goal 4 1 k :=
  upto1 (goal 4 1)
    (W020410.transfer W020410.sign)
    (W020411.transfer W020411.sign)
private theorem at4_2 : ∀ k : Band, k ≤ 2 → goal 4 2 k :=
  upto2 (goal 4 2)
    (W020420.transfer W020420.sign)
    (W020421.transfer W020421.sign)
    (W020422.transfer W020422.sign)
private theorem at4_3 : ∀ k : Band, k ≤ 3 → goal 4 3 k :=
  upto3 (goal 4 3)
    (W020430.transfer W020430.sign)
    (W020431.transfer W020431.sign)
    (W020432.transfer W020432.sign)
    (W020433.transfer W020433.sign)
private theorem at4_4 : ∀ k : Band, k ≤ 4 → goal 4 4 k :=
  upto4 (goal 4 4)
    (W020440.transfer W020440.sign)
    (W020441.transfer W020441.sign)
    (W020442.transfer W020442.sign)
    (W020443.transfer W020443.sign)
    (W020444.transfer W020444.sign)
private theorem at4 : ∀ j : Band, j ≤ 4 → ∀ k, k ≤ j → goal 4 j k :=
  upto4 (fun j => ∀ k, k ≤ j → goal 4 j k)
    at4_0 at4_1 at4_2 at4_3 at4_4
private theorem at5_0 : ∀ k : Band, k ≤ 0 → goal 5 0 k :=
  upto0 (goal 5 0)
    (W020500.transfer W020500.sign)
private theorem at5_1 : ∀ k : Band, k ≤ 1 → goal 5 1 k :=
  upto1 (goal 5 1)
    (W020510.transfer W020510.sign)
    (W020511.transfer W020511.sign)
private theorem at5_2 : ∀ k : Band, k ≤ 2 → goal 5 2 k :=
  upto2 (goal 5 2)
    (W020520.transfer W020520.sign)
    (W020521.transfer W020521.sign)
    (W020522.transfer W020522.sign)
private theorem at5_3 : ∀ k : Band, k ≤ 3 → goal 5 3 k :=
  upto3 (goal 5 3)
    (W020530.transfer W020530.sign)
    (W020531.transfer W020531.sign)
    (W020532.transfer W020532.sign)
    (W020533.transfer W020533.sign)
private theorem at5_4 : ∀ k : Band, k ≤ 4 → goal 5 4 k :=
  upto4 (goal 5 4)
    (W020540.transfer W020540.sign)
    (W020541.transfer W020541.sign)
    (W020542.transfer W020542.sign)
    (W020543.transfer W020543.sign)
    (W020544.transfer W020544.sign)
private theorem at5_5 : ∀ k : Band, k ≤ 5 → goal 5 5 k :=
  upto5 (goal 5 5)
    (W020550.transfer W020550.sign)
    (W020551.transfer W020551.sign)
    (W020552.transfer W020552.sign)
    (W020553.transfer W020553.sign)
    (W020554.transfer W020554.sign)
    (W020555.transfer W020555.sign)
private theorem at5 : ∀ j : Band, j ≤ 5 → ∀ k, k ≤ j → goal 5 j k :=
  upto5 (fun j => ∀ k, k ≤ j → goal 5 j k)
    at5_0 at5_1 at5_2 at5_3 at5_4 at5_5

theorem complete : AllFor 2 :=
  fun i j k hj hk =>
    upto5 (fun i => ∀ j, j ≤ i → ∀ k, k ≤ j → goal i j k)
      at0 at1 at2 at3 at4 at5 i ((by decide : ∀ c : Band, c ≤ 5) i) j hj k hk

end Col02
end T17.Anchors.PlainProof
