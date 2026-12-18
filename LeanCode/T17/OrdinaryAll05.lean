import T17.OrdinaryFinite
import T17.OrdinarySign05B00
import T17.OrdinarySign05B01
import T17.OrdinarySign05B02
import T17.OrdinarySign05B03
import T17.OrdinarySign05B04
import T17.OrdinarySign05B05
import T17.OrdinarySign05B06
import T17.OrdinarySign05B07
import T17.LabelsTransfer05

namespace T17.Anchors.PlainProof

namespace Col05
def goal (i j k : Band) := ActiveSign (approx 5) (endpointWitness 5) i j k
private theorem at0_0 : ∀ k : Band, k ≤ 0 → goal 0 0 k :=
  upto0 (goal 0 0)
    (W050000.transfer W050000.sign)
private theorem at0 : ∀ j : Band, j ≤ 0 → ∀ k, k ≤ j → goal 0 j k :=
  upto0 (fun j => ∀ k, k ≤ j → goal 0 j k)
    at0_0
private theorem at1_0 : ∀ k : Band, k ≤ 0 → goal 1 0 k :=
  upto0 (goal 1 0)
    (W050100.transfer W050100.sign)
private theorem at1_1 : ∀ k : Band, k ≤ 1 → goal 1 1 k :=
  upto1 (goal 1 1)
    (W050110.transfer W050110.sign)
    (W050111.transfer W050111.sign)
private theorem at1 : ∀ j : Band, j ≤ 1 → ∀ k, k ≤ j → goal 1 j k :=
  upto1 (fun j => ∀ k, k ≤ j → goal 1 j k)
    at1_0 at1_1
private theorem at2_0 : ∀ k : Band, k ≤ 0 → goal 2 0 k :=
  upto0 (goal 2 0)
    (W050200.transfer W050200.sign)
private theorem at2_1 : ∀ k : Band, k ≤ 1 → goal 2 1 k :=
  upto1 (goal 2 1)
    (W050210.transfer W050210.sign)
    (W050211.transfer W050211.sign)
private theorem at2_2 : ∀ k : Band, k ≤ 2 → goal 2 2 k :=
  upto2 (goal 2 2)
    (W050220.transfer W050220.sign)
    (W050221.transfer W050221.sign)
    (W050222.transfer W050222.sign)
private theorem at2 : ∀ j : Band, j ≤ 2 → ∀ k, k ≤ j → goal 2 j k :=
  upto2 (fun j => ∀ k, k ≤ j → goal 2 j k)
    at2_0 at2_1 at2_2
private theorem at3_0 : ∀ k : Band, k ≤ 0 → goal 3 0 k :=
  upto0 (goal 3 0)
    (W050300.transfer W050300.sign)
private theorem at3_1 : ∀ k : Band, k ≤ 1 → goal 3 1 k :=
  upto1 (goal 3 1)
    (W050310.transfer W050310.sign)
    (W050311.transfer W050311.sign)
private theorem at3_2 : ∀ k : Band, k ≤ 2 → goal 3 2 k :=
  upto2 (goal 3 2)
    (W050320.transfer W050320.sign)
    (W050321.transfer W050321.sign)
    (W050322.transfer W050322.sign)
private theorem at3_3 : ∀ k : Band, k ≤ 3 → goal 3 3 k :=
  upto3 (goal 3 3)
    (W050330.transfer W050330.sign)
    (W050331.transfer W050331.sign)
    (W050332.transfer W050332.sign)
    (W050333.transfer W050333.sign)
private theorem at3 : ∀ j : Band, j ≤ 3 → ∀ k, k ≤ j → goal 3 j k :=
  upto3 (fun j => ∀ k, k ≤ j → goal 3 j k)
    at3_0 at3_1 at3_2 at3_3
private theorem at4_0 : ∀ k : Band, k ≤ 0 → goal 4 0 k :=
  upto0 (goal 4 0)
    (W050400.transfer W050400.sign)
private theorem at4_1 : ∀ k : Band, k ≤ 1 → goal 4 1 k :=
  upto1 (goal 4 1)
    (W050410.transfer W050410.sign)
    (W050411.transfer W050411.sign)
private theorem at4_2 : ∀ k : Band, k ≤ 2 → goal 4 2 k :=
  upto2 (goal 4 2)
    (W050420.transfer W050420.sign)
    (W050421.transfer W050421.sign)
    (W050422.transfer W050422.sign)
private theorem at4_3 : ∀ k : Band, k ≤ 3 → goal 4 3 k :=
  upto3 (goal 4 3)
    (W050430.transfer W050430.sign)
    (W050431.transfer W050431.sign)
    (W050432.transfer W050432.sign)
    (W050433.transfer W050433.sign)
private theorem at4_4 : ∀ k : Band, k ≤ 4 → goal 4 4 k :=
  upto4 (goal 4 4)
    (W050440.transfer W050440.sign)
    (W050441.transfer W050441.sign)
    (W050442.transfer W050442.sign)
    (W050443.transfer W050443.sign)
    (W050444.transfer W050444.sign)
private theorem at4 : ∀ j : Band, j ≤ 4 → ∀ k, k ≤ j → goal 4 j k :=
  upto4 (fun j => ∀ k, k ≤ j → goal 4 j k)
    at4_0 at4_1 at4_2 at4_3 at4_4
private theorem at5_0 : ∀ k : Band, k ≤ 0 → goal 5 0 k :=
  upto0 (goal 5 0)
    (W050500.transfer W050500.sign)
private theorem at5_1 : ∀ k : Band, k ≤ 1 → goal 5 1 k :=
  upto1 (goal 5 1)
    (W050510.transfer W050510.sign)
    (W050511.transfer W050511.sign)
private theorem at5_2 : ∀ k : Band, k ≤ 2 → goal 5 2 k :=
  upto2 (goal 5 2)
    (W050520.transfer W050520.sign)
    (W050521.transfer W050521.sign)
    (W050522.transfer W050522.sign)
private theorem at5_3 : ∀ k : Band, k ≤ 3 → goal 5 3 k :=
  upto3 (goal 5 3)
    (W050530.transfer W050530.sign)
    (W050531.transfer W050531.sign)
    (W050532.transfer W050532.sign)
    (W050533.transfer W050533.sign)
private theorem at5_4 : ∀ k : Band, k ≤ 4 → goal 5 4 k :=
  upto4 (goal 5 4)
    (W050540.transfer W050540.sign)
    (W050541.transfer W050541.sign)
    (W050542.transfer W050542.sign)
    (W050543.transfer W050543.sign)
    (W050544.transfer W050544.sign)
private theorem at5_5 : ∀ k : Band, k ≤ 5 → goal 5 5 k :=
  upto5 (goal 5 5)
    (W050550.transfer W050550.sign)
    (W050551.transfer W050551.sign)
    (W050552.transfer W050552.sign)
    (W050553.transfer W050553.sign)
    (W050554.transfer W050554.sign)
    (W050555.transfer W050555.sign)
private theorem at5 : ∀ j : Band, j ≤ 5 → ∀ k, k ≤ j → goal 5 j k :=
  upto5 (fun j => ∀ k, k ≤ j → goal 5 j k)
    at5_0 at5_1 at5_2 at5_3 at5_4 at5_5

theorem complete : AllFor 5 :=
  fun i j k hj hk =>
    upto5 (fun i => ∀ j, j ≤ i → ∀ k, k ≤ j → goal i j k)
      at0 at1 at2 at3 at4 at5 i ((by decide : ∀ c : Band, c ≤ 5) i) j hj k hk

end Col05
end T17.Anchors.PlainProof
