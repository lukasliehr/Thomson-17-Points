import T17.OrdinaryFinite
import T17.OrdinarySign09B00
import T17.OrdinarySign09B01
import T17.OrdinarySign09B02
import T17.OrdinarySign09B03
import T17.OrdinarySign09B04
import T17.OrdinarySign09B05
import T17.OrdinarySign09B06
import T17.OrdinarySign09B07
import T17.OrdinarySign09B08
import T17.OrdinarySign09B09
import T17.OrdinarySign09B10
import T17.OrdinarySign09B11
import T17.LabelsTransfer09

namespace T17.Anchors.PlainProof

namespace Col09
def goal (i j k : Band) := ActiveSign (approx 9) (endpointWitness 9) i j k
private theorem at0_0 : ∀ k : Band, k ≤ 0 → goal 0 0 k :=
  upto0 (goal 0 0)
    (W090000.transfer W090000.sign)
private theorem at0 : ∀ j : Band, j ≤ 0 → ∀ k, k ≤ j → goal 0 j k :=
  upto0 (fun j => ∀ k, k ≤ j → goal 0 j k)
    at0_0
private theorem at1_0 : ∀ k : Band, k ≤ 0 → goal 1 0 k :=
  upto0 (goal 1 0)
    (W090100.transfer W090100.sign)
private theorem at1_1 : ∀ k : Band, k ≤ 1 → goal 1 1 k :=
  upto1 (goal 1 1)
    (W090110.transfer W090110.sign)
    (W090111.transfer W090111.sign)
private theorem at1 : ∀ j : Band, j ≤ 1 → ∀ k, k ≤ j → goal 1 j k :=
  upto1 (fun j => ∀ k, k ≤ j → goal 1 j k)
    at1_0 at1_1
private theorem at2_0 : ∀ k : Band, k ≤ 0 → goal 2 0 k :=
  upto0 (goal 2 0)
    (W090200.transfer W090200.sign)
private theorem at2_1 : ∀ k : Band, k ≤ 1 → goal 2 1 k :=
  upto1 (goal 2 1)
    (W090210.transfer W090210.sign)
    (W090211.transfer W090211.sign)
private theorem at2_2 : ∀ k : Band, k ≤ 2 → goal 2 2 k :=
  upto2 (goal 2 2)
    (W090220.transfer W090220.sign)
    (W090221.transfer W090221.sign)
    (W090222.transfer W090222.sign)
private theorem at2 : ∀ j : Band, j ≤ 2 → ∀ k, k ≤ j → goal 2 j k :=
  upto2 (fun j => ∀ k, k ≤ j → goal 2 j k)
    at2_0 at2_1 at2_2
private theorem at3_0 : ∀ k : Band, k ≤ 0 → goal 3 0 k :=
  upto0 (goal 3 0)
    (W090300.transfer W090300.sign)
private theorem at3_1 : ∀ k : Band, k ≤ 1 → goal 3 1 k :=
  upto1 (goal 3 1)
    (W090310.transfer W090310.sign)
    (W090311.transfer W090311.sign)
private theorem at3_2 : ∀ k : Band, k ≤ 2 → goal 3 2 k :=
  upto2 (goal 3 2)
    (W090320.transfer W090320.sign)
    (W090321.transfer W090321.sign)
    (W090322.transfer W090322.sign)
private theorem at3_3 : ∀ k : Band, k ≤ 3 → goal 3 3 k :=
  upto3 (goal 3 3)
    (W090330.transfer W090330.sign)
    (W090331.transfer W090331.sign)
    (W090332.transfer W090332.sign)
    (W090333.transfer W090333.sign)
private theorem at3 : ∀ j : Band, j ≤ 3 → ∀ k, k ≤ j → goal 3 j k :=
  upto3 (fun j => ∀ k, k ≤ j → goal 3 j k)
    at3_0 at3_1 at3_2 at3_3
private theorem at4_0 : ∀ k : Band, k ≤ 0 → goal 4 0 k :=
  upto0 (goal 4 0)
    (W090400.transfer W090400.sign)
private theorem at4_1 : ∀ k : Band, k ≤ 1 → goal 4 1 k :=
  upto1 (goal 4 1)
    (W090410.transfer W090410.sign)
    (W090411.transfer W090411.sign)
private theorem at4_2 : ∀ k : Band, k ≤ 2 → goal 4 2 k :=
  upto2 (goal 4 2)
    (W090420.transfer W090420.sign)
    (W090421.transfer W090421.sign)
    (W090422.transfer W090422.sign)
private theorem at4_3 : ∀ k : Band, k ≤ 3 → goal 4 3 k :=
  upto3 (goal 4 3)
    (W090430.transfer W090430.sign)
    (W090431.transfer W090431.sign)
    (W090432.transfer W090432.sign)
    (W090433.transfer W090433.sign)
private theorem at4_4 : ∀ k : Band, k ≤ 4 → goal 4 4 k :=
  upto4 (goal 4 4)
    (W090440.transfer W090440.sign)
    (W090441.transfer W090441.sign)
    (W090442.transfer W090442.sign)
    (W090443.transfer W090443.sign)
    (W090444.transfer W090444.sign)
private theorem at4 : ∀ j : Band, j ≤ 4 → ∀ k, k ≤ j → goal 4 j k :=
  upto4 (fun j => ∀ k, k ≤ j → goal 4 j k)
    at4_0 at4_1 at4_2 at4_3 at4_4
private theorem at5_0 : ∀ k : Band, k ≤ 0 → goal 5 0 k :=
  upto0 (goal 5 0)
    (W090500.transfer W090500.sign)
private theorem at5_1 : ∀ k : Band, k ≤ 1 → goal 5 1 k :=
  upto1 (goal 5 1)
    (W090510.transfer W090510.sign)
    (W090511.transfer W090511.sign)
private theorem at5_2 : ∀ k : Band, k ≤ 2 → goal 5 2 k :=
  upto2 (goal 5 2)
    (W090520.transfer W090520.sign)
    (W090521.transfer W090521.sign)
    (W090522.transfer W090522.sign)
private theorem at5_3 : ∀ k : Band, k ≤ 3 → goal 5 3 k :=
  upto3 (goal 5 3)
    (W090530.transfer W090530.sign)
    (W090531.transfer W090531.sign)
    (W090532.transfer W090532.sign)
    (W090533.transfer W090533.sign)
private theorem at5_4 : ∀ k : Band, k ≤ 4 → goal 5 4 k :=
  upto4 (goal 5 4)
    (W090540.transfer W090540.sign)
    (W090541.transfer W090541.sign)
    (W090542.transfer W090542.sign)
    (W090543.transfer W090543.sign)
    (W090544.transfer W090544.sign)
private theorem at5_5 : ∀ k : Band, k ≤ 5 → goal 5 5 k :=
  upto5 (goal 5 5)
    (W090550.transfer W090550.sign)
    (W090551.transfer W090551.sign)
    (W090552.transfer W090552.sign)
    (W090553.transfer W090553.sign)
    (W090554.transfer W090554.sign)
    (W090555.transfer W090555.sign)
private theorem at5 : ∀ j : Band, j ≤ 5 → ∀ k, k ≤ j → goal 5 j k :=
  upto5 (fun j => ∀ k, k ≤ j → goal 5 j k)
    at5_0 at5_1 at5_2 at5_3 at5_4 at5_5

theorem complete : AllFor 9 :=
  fun i j k hj hk =>
    upto5 (fun i => ∀ j, j ≤ i → ∀ k, k ≤ j → goal i j k)
      at0 at1 at2 at3 at4 at5 i ((by decide : ∀ c : Band, c ≤ 5) i) j hj k hk

end Col09
end T17.Anchors.PlainProof
