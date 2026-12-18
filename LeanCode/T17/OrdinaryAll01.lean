import T17.OrdinaryFinite
import T17.OrdinarySign01B00
import T17.OrdinarySign01B01
import T17.OrdinarySign01B02
import T17.OrdinarySign01B03
import T17.OrdinarySign01B04
import T17.OrdinarySign01B05
import T17.OrdinarySign01B06
import T17.OrdinarySign01B07
import T17.OrdinarySign01B08
import T17.OrdinarySign01B09
import T17.OrdinarySign01B10
import T17.LabelsTransfer01

namespace T17.Anchors.PlainProof

namespace Col01
def goal (i j k : Band) := ActiveSign (approx 1) (endpointWitness 1) i j k
private theorem at0_0 : ∀ k : Band, k ≤ 0 → goal 0 0 k :=
  upto0 (goal 0 0)
    (W010000.transfer W010000.sign)
private theorem at0 : ∀ j : Band, j ≤ 0 → ∀ k, k ≤ j → goal 0 j k :=
  upto0 (fun j => ∀ k, k ≤ j → goal 0 j k)
    at0_0
private theorem at1_0 : ∀ k : Band, k ≤ 0 → goal 1 0 k :=
  upto0 (goal 1 0)
    (W010100.transfer W010100.sign)
private theorem at1_1 : ∀ k : Band, k ≤ 1 → goal 1 1 k :=
  upto1 (goal 1 1)
    (W010110.transfer W010110.sign)
    (W010111.transfer W010111.sign)
private theorem at1 : ∀ j : Band, j ≤ 1 → ∀ k, k ≤ j → goal 1 j k :=
  upto1 (fun j => ∀ k, k ≤ j → goal 1 j k)
    at1_0 at1_1
private theorem at2_0 : ∀ k : Band, k ≤ 0 → goal 2 0 k :=
  upto0 (goal 2 0)
    (W010200.transfer W010200.sign)
private theorem at2_1 : ∀ k : Band, k ≤ 1 → goal 2 1 k :=
  upto1 (goal 2 1)
    (W010210.transfer W010210.sign)
    (W010211.transfer W010211.sign)
private theorem at2_2 : ∀ k : Band, k ≤ 2 → goal 2 2 k :=
  upto2 (goal 2 2)
    (W010220.transfer W010220.sign)
    (W010221.transfer W010221.sign)
    (W010222.transfer W010222.sign)
private theorem at2 : ∀ j : Band, j ≤ 2 → ∀ k, k ≤ j → goal 2 j k :=
  upto2 (fun j => ∀ k, k ≤ j → goal 2 j k)
    at2_0 at2_1 at2_2
private theorem at3_0 : ∀ k : Band, k ≤ 0 → goal 3 0 k :=
  upto0 (goal 3 0)
    (W010300.transfer W010300.sign)
private theorem at3_1 : ∀ k : Band, k ≤ 1 → goal 3 1 k :=
  upto1 (goal 3 1)
    (W010310.transfer W010310.sign)
    (W010311.transfer W010311.sign)
private theorem at3_2 : ∀ k : Band, k ≤ 2 → goal 3 2 k :=
  upto2 (goal 3 2)
    (W010320.transfer W010320.sign)
    (W010321.transfer W010321.sign)
    (W010322.transfer W010322.sign)
private theorem at3_3 : ∀ k : Band, k ≤ 3 → goal 3 3 k :=
  upto3 (goal 3 3)
    (W010330.transfer W010330.sign)
    (W010331.transfer W010331.sign)
    (W010332.transfer W010332.sign)
    (W010333.transfer W010333.sign)
private theorem at3 : ∀ j : Band, j ≤ 3 → ∀ k, k ≤ j → goal 3 j k :=
  upto3 (fun j => ∀ k, k ≤ j → goal 3 j k)
    at3_0 at3_1 at3_2 at3_3
private theorem at4_0 : ∀ k : Band, k ≤ 0 → goal 4 0 k :=
  upto0 (goal 4 0)
    (W010400.transfer W010400.sign)
private theorem at4_1 : ∀ k : Band, k ≤ 1 → goal 4 1 k :=
  upto1 (goal 4 1)
    (W010410.transfer W010410.sign)
    (W010411.transfer W010411.sign)
private theorem at4_2 : ∀ k : Band, k ≤ 2 → goal 4 2 k :=
  upto2 (goal 4 2)
    (W010420.transfer W010420.sign)
    (W010421.transfer W010421.sign)
    (W010422.transfer W010422.sign)
private theorem at4_3 : ∀ k : Band, k ≤ 3 → goal 4 3 k :=
  upto3 (goal 4 3)
    (W010430.transfer W010430.sign)
    (W010431.transfer W010431.sign)
    (W010432.transfer W010432.sign)
    (W010433.transfer W010433.sign)
private theorem at4_4 : ∀ k : Band, k ≤ 4 → goal 4 4 k :=
  upto4 (goal 4 4)
    (W010440.transfer W010440.sign)
    (W010441.transfer W010441.sign)
    (W010442.transfer W010442.sign)
    (W010443.transfer W010443.sign)
    (W010444.transfer W010444.sign)
private theorem at4 : ∀ j : Band, j ≤ 4 → ∀ k, k ≤ j → goal 4 j k :=
  upto4 (fun j => ∀ k, k ≤ j → goal 4 j k)
    at4_0 at4_1 at4_2 at4_3 at4_4
private theorem at5_0 : ∀ k : Band, k ≤ 0 → goal 5 0 k :=
  upto0 (goal 5 0)
    (W010500.transfer W010500.sign)
private theorem at5_1 : ∀ k : Band, k ≤ 1 → goal 5 1 k :=
  upto1 (goal 5 1)
    (W010510.transfer W010510.sign)
    (W010511.transfer W010511.sign)
private theorem at5_2 : ∀ k : Band, k ≤ 2 → goal 5 2 k :=
  upto2 (goal 5 2)
    (W010520.transfer W010520.sign)
    (W010521.transfer W010521.sign)
    (W010522.transfer W010522.sign)
private theorem at5_3 : ∀ k : Band, k ≤ 3 → goal 5 3 k :=
  upto3 (goal 5 3)
    (W010530.transfer W010530.sign)
    (W010531.transfer W010531.sign)
    (W010532.transfer W010532.sign)
    (W010533.transfer W010533.sign)
private theorem at5_4 : ∀ k : Band, k ≤ 4 → goal 5 4 k :=
  upto4 (goal 5 4)
    (W010540.transfer W010540.sign)
    (W010541.transfer W010541.sign)
    (W010542.transfer W010542.sign)
    (W010543.transfer W010543.sign)
    (W010544.transfer W010544.sign)
private theorem at5_5 : ∀ k : Band, k ≤ 5 → goal 5 5 k :=
  upto5 (goal 5 5)
    (W010550.transfer W010550.sign)
    (W010551.transfer W010551.sign)
    (W010552.transfer W010552.sign)
    (W010553.transfer W010553.sign)
    (W010554.transfer W010554.sign)
    (W010555.transfer W010555.sign)
private theorem at5 : ∀ j : Band, j ≤ 5 → ∀ k, k ≤ j → goal 5 j k :=
  upto5 (fun j => ∀ k, k ≤ j → goal 5 j k)
    at5_0 at5_1 at5_2 at5_3 at5_4 at5_5

theorem complete : AllFor 1 :=
  fun i j k hj hk =>
    upto5 (fun i => ∀ j, j ≤ i → ∀ k, k ≤ j → goal i j k)
      at0 at1 at2 at3 at4 at5 i ((by decide : ∀ c : Band, c ≤ 5) i) j hj k hk

end Col01
end T17.Anchors.PlainProof
