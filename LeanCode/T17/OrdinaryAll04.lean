import T17.OrdinaryFinite
import T17.OrdinarySign04B00
import T17.OrdinarySign04B01
import T17.OrdinarySign04B02
import T17.OrdinarySign04B03
import T17.OrdinarySign04B04
import T17.OrdinarySign04B05
import T17.OrdinarySign04B06
import T17.OrdinarySign04B07
import T17.OrdinarySign04B08
import T17.LabelsTransfer04

namespace T17.Anchors.PlainProof

namespace Col04
def goal (i j k : Band) := ActiveSign (approx 4) (endpointWitness 4) i j k
private theorem at0_0 : ∀ k : Band, k ≤ 0 → goal 0 0 k :=
  upto0 (goal 0 0)
    (W040000.transfer W040000.sign)
private theorem at0 : ∀ j : Band, j ≤ 0 → ∀ k, k ≤ j → goal 0 j k :=
  upto0 (fun j => ∀ k, k ≤ j → goal 0 j k)
    at0_0
private theorem at1_0 : ∀ k : Band, k ≤ 0 → goal 1 0 k :=
  upto0 (goal 1 0)
    (W040100.transfer W040100.sign)
private theorem at1_1 : ∀ k : Band, k ≤ 1 → goal 1 1 k :=
  upto1 (goal 1 1)
    (W040110.transfer W040110.sign)
    (W040111.transfer W040111.sign)
private theorem at1 : ∀ j : Band, j ≤ 1 → ∀ k, k ≤ j → goal 1 j k :=
  upto1 (fun j => ∀ k, k ≤ j → goal 1 j k)
    at1_0 at1_1
private theorem at2_0 : ∀ k : Band, k ≤ 0 → goal 2 0 k :=
  upto0 (goal 2 0)
    (W040200.transfer W040200.sign)
private theorem at2_1 : ∀ k : Band, k ≤ 1 → goal 2 1 k :=
  upto1 (goal 2 1)
    (W040210.transfer W040210.sign)
    (W040211.transfer W040211.sign)
private theorem at2_2 : ∀ k : Band, k ≤ 2 → goal 2 2 k :=
  upto2 (goal 2 2)
    (W040220.transfer W040220.sign)
    (W040221.transfer W040221.sign)
    (W040222.transfer W040222.sign)
private theorem at2 : ∀ j : Band, j ≤ 2 → ∀ k, k ≤ j → goal 2 j k :=
  upto2 (fun j => ∀ k, k ≤ j → goal 2 j k)
    at2_0 at2_1 at2_2
private theorem at3_0 : ∀ k : Band, k ≤ 0 → goal 3 0 k :=
  upto0 (goal 3 0)
    (W040300.transfer W040300.sign)
private theorem at3_1 : ∀ k : Band, k ≤ 1 → goal 3 1 k :=
  upto1 (goal 3 1)
    (W040310.transfer W040310.sign)
    (W040311.transfer W040311.sign)
private theorem at3_2 : ∀ k : Band, k ≤ 2 → goal 3 2 k :=
  upto2 (goal 3 2)
    (W040320.transfer W040320.sign)
    (W040321.transfer W040321.sign)
    (W040322.transfer W040322.sign)
private theorem at3_3 : ∀ k : Band, k ≤ 3 → goal 3 3 k :=
  upto3 (goal 3 3)
    (W040330.transfer W040330.sign)
    (W040331.transfer W040331.sign)
    (W040332.transfer W040332.sign)
    (W040333.transfer W040333.sign)
private theorem at3 : ∀ j : Band, j ≤ 3 → ∀ k, k ≤ j → goal 3 j k :=
  upto3 (fun j => ∀ k, k ≤ j → goal 3 j k)
    at3_0 at3_1 at3_2 at3_3
private theorem at4_0 : ∀ k : Band, k ≤ 0 → goal 4 0 k :=
  upto0 (goal 4 0)
    (W040400.transfer W040400.sign)
private theorem at4_1 : ∀ k : Band, k ≤ 1 → goal 4 1 k :=
  upto1 (goal 4 1)
    (W040410.transfer W040410.sign)
    (W040411.transfer W040411.sign)
private theorem at4_2 : ∀ k : Band, k ≤ 2 → goal 4 2 k :=
  upto2 (goal 4 2)
    (W040420.transfer W040420.sign)
    (W040421.transfer W040421.sign)
    (W040422.transfer W040422.sign)
private theorem at4_3 : ∀ k : Band, k ≤ 3 → goal 4 3 k :=
  upto3 (goal 4 3)
    (W040430.transfer W040430.sign)
    (W040431.transfer W040431.sign)
    (W040432.transfer W040432.sign)
    (W040433.transfer W040433.sign)
private theorem at4_4 : ∀ k : Band, k ≤ 4 → goal 4 4 k :=
  upto4 (goal 4 4)
    (W040440.transfer W040440.sign)
    (W040441.transfer W040441.sign)
    (W040442.transfer W040442.sign)
    (W040443.transfer W040443.sign)
    (W040444.transfer W040444.sign)
private theorem at4 : ∀ j : Band, j ≤ 4 → ∀ k, k ≤ j → goal 4 j k :=
  upto4 (fun j => ∀ k, k ≤ j → goal 4 j k)
    at4_0 at4_1 at4_2 at4_3 at4_4
private theorem at5_0 : ∀ k : Band, k ≤ 0 → goal 5 0 k :=
  upto0 (goal 5 0)
    (W040500.transfer W040500.sign)
private theorem at5_1 : ∀ k : Band, k ≤ 1 → goal 5 1 k :=
  upto1 (goal 5 1)
    (W040510.transfer W040510.sign)
    (W040511.transfer W040511.sign)
private theorem at5_2 : ∀ k : Band, k ≤ 2 → goal 5 2 k :=
  upto2 (goal 5 2)
    (W040520.transfer W040520.sign)
    (W040521.transfer W040521.sign)
    (W040522.transfer W040522.sign)
private theorem at5_3 : ∀ k : Band, k ≤ 3 → goal 5 3 k :=
  upto3 (goal 5 3)
    (W040530.transfer W040530.sign)
    (W040531.transfer W040531.sign)
    (W040532.transfer W040532.sign)
    (W040533.transfer W040533.sign)
private theorem at5_4 : ∀ k : Band, k ≤ 4 → goal 5 4 k :=
  upto4 (goal 5 4)
    (W040540.transfer W040540.sign)
    (W040541.transfer W040541.sign)
    (W040542.transfer W040542.sign)
    (W040543.transfer W040543.sign)
    (W040544.transfer W040544.sign)
private theorem at5_5 : ∀ k : Band, k ≤ 5 → goal 5 5 k :=
  upto5 (goal 5 5)
    (W040550.transfer W040550.sign)
    (W040551.transfer W040551.sign)
    (W040552.transfer W040552.sign)
    (W040553.transfer W040553.sign)
    (W040554.transfer W040554.sign)
    (W040555.transfer W040555.sign)
private theorem at5 : ∀ j : Band, j ≤ 5 → ∀ k, k ≤ j → goal 5 j k :=
  upto5 (fun j => ∀ k, k ≤ j → goal 5 j k)
    at5_0 at5_1 at5_2 at5_3 at5_4 at5_5

theorem complete : AllFor 4 :=
  fun i j k hj hk =>
    upto5 (fun i => ∀ j, j ≤ i → ∀ k, k ≤ j → goal i j k)
      at0 at1 at2 at3 at4 at5 i ((by decide : ∀ c : Band, c ≤ 5) i) j hj k hk

end Col04
end T17.Anchors.PlainProof
