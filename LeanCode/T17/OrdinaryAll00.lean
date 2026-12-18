import T17.OrdinaryFinite
import T17.OrdinarySign00B00
import T17.OrdinarySign00B01
import T17.OrdinarySign00B02
import T17.OrdinarySign00B03
import T17.OrdinarySign00B04
import T17.OrdinarySign00B05
import T17.OrdinarySign00B06
import T17.OrdinarySign00B07
import T17.OrdinarySign00B08
import T17.OrdinarySign00B09
import T17.OrdinarySign00B10
import T17.OrdinarySign00B11
import T17.OrdinarySign00B12
import T17.OrdinarySign00B13
import T17.LabelsTransfer00

namespace T17.Anchors.PlainProof

namespace Col00
def goal (i j k : Band) := ActiveSign (approx 0) (endpointWitness 0) i j k
private theorem at0_0 : ∀ k : Band, k ≤ 0 → goal 0 0 k :=
  upto0 (goal 0 0)
    (W000000.transfer W000000.sign)
private theorem at0 : ∀ j : Band, j ≤ 0 → ∀ k, k ≤ j → goal 0 j k :=
  upto0 (fun j => ∀ k, k ≤ j → goal 0 j k)
    at0_0
private theorem at1_0 : ∀ k : Band, k ≤ 0 → goal 1 0 k :=
  upto0 (goal 1 0)
    (W000100.transfer W000100.sign)
private theorem at1_1 : ∀ k : Band, k ≤ 1 → goal 1 1 k :=
  upto1 (goal 1 1)
    (W000110.transfer W000110.sign)
    (W000111.transfer W000111.sign)
private theorem at1 : ∀ j : Band, j ≤ 1 → ∀ k, k ≤ j → goal 1 j k :=
  upto1 (fun j => ∀ k, k ≤ j → goal 1 j k)
    at1_0 at1_1
private theorem at2_0 : ∀ k : Band, k ≤ 0 → goal 2 0 k :=
  upto0 (goal 2 0)
    (W000200.transfer W000200.sign)
private theorem at2_1 : ∀ k : Band, k ≤ 1 → goal 2 1 k :=
  upto1 (goal 2 1)
    (W000210.transfer W000210.sign)
    (W000211.transfer W000211.sign)
private theorem at2_2 : ∀ k : Band, k ≤ 2 → goal 2 2 k :=
  upto2 (goal 2 2)
    (W000220.transfer W000220.sign)
    (W000221.transfer W000221.sign)
    (W000222.transfer W000222.sign)
private theorem at2 : ∀ j : Band, j ≤ 2 → ∀ k, k ≤ j → goal 2 j k :=
  upto2 (fun j => ∀ k, k ≤ j → goal 2 j k)
    at2_0 at2_1 at2_2
private theorem at3_0 : ∀ k : Band, k ≤ 0 → goal 3 0 k :=
  upto0 (goal 3 0)
    (W000300.transfer W000300.sign)
private theorem at3_1 : ∀ k : Band, k ≤ 1 → goal 3 1 k :=
  upto1 (goal 3 1)
    (W000310.transfer W000310.sign)
    (W000311.transfer W000311.sign)
private theorem at3_2 : ∀ k : Band, k ≤ 2 → goal 3 2 k :=
  upto2 (goal 3 2)
    (W000320.transfer W000320.sign)
    (W000321.transfer W000321.sign)
    (W000322.transfer W000322.sign)
private theorem at3_3 : ∀ k : Band, k ≤ 3 → goal 3 3 k :=
  upto3 (goal 3 3)
    (W000330.transfer W000330.sign)
    (W000331.transfer W000331.sign)
    (W000332.transfer W000332.sign)
    (W000333.transfer W000333.sign)
private theorem at3 : ∀ j : Band, j ≤ 3 → ∀ k, k ≤ j → goal 3 j k :=
  upto3 (fun j => ∀ k, k ≤ j → goal 3 j k)
    at3_0 at3_1 at3_2 at3_3
private theorem at4_0 : ∀ k : Band, k ≤ 0 → goal 4 0 k :=
  upto0 (goal 4 0)
    (W000400.transfer W000400.sign)
private theorem at4_1 : ∀ k : Band, k ≤ 1 → goal 4 1 k :=
  upto1 (goal 4 1)
    (W000410.transfer W000410.sign)
    (W000411.transfer W000411.sign)
private theorem at4_2 : ∀ k : Band, k ≤ 2 → goal 4 2 k :=
  upto2 (goal 4 2)
    (W000420.transfer W000420.sign)
    (W000421.transfer W000421.sign)
    (W000422.transfer W000422.sign)
private theorem at4_3 : ∀ k : Band, k ≤ 3 → goal 4 3 k :=
  upto3 (goal 4 3)
    (W000430.transfer W000430.sign)
    (W000431.transfer W000431.sign)
    (W000432.transfer W000432.sign)
    (W000433.transfer W000433.sign)
private theorem at4_4 : ∀ k : Band, k ≤ 4 → goal 4 4 k :=
  upto4 (goal 4 4)
    (W000440.transfer W000440.sign)
    (W000441.transfer W000441.sign)
    (W000442.transfer W000442.sign)
    (W000443.transfer W000443.sign)
    (W000444.transfer W000444.sign)
private theorem at4 : ∀ j : Band, j ≤ 4 → ∀ k, k ≤ j → goal 4 j k :=
  upto4 (fun j => ∀ k, k ≤ j → goal 4 j k)
    at4_0 at4_1 at4_2 at4_3 at4_4
private theorem at5_0 : ∀ k : Band, k ≤ 0 → goal 5 0 k :=
  upto0 (goal 5 0)
    (W000500.transfer W000500.sign)
private theorem at5_1 : ∀ k : Band, k ≤ 1 → goal 5 1 k :=
  upto1 (goal 5 1)
    (W000510.transfer W000510.sign)
    (W000511.transfer W000511.sign)
private theorem at5_2 : ∀ k : Band, k ≤ 2 → goal 5 2 k :=
  upto2 (goal 5 2)
    (W000520.transfer W000520.sign)
    (W000521.transfer W000521.sign)
    (W000522.transfer W000522.sign)
private theorem at5_3 : ∀ k : Band, k ≤ 3 → goal 5 3 k :=
  upto3 (goal 5 3)
    (W000530.transfer W000530.sign)
    (W000531.transfer W000531.sign)
    (W000532.transfer W000532.sign)
    (W000533.transfer W000533.sign)
private theorem at5_4 : ∀ k : Band, k ≤ 4 → goal 5 4 k :=
  upto4 (goal 5 4)
    (W000540.transfer W000540.sign)
    (W000541.transfer W000541.sign)
    (W000542.transfer W000542.sign)
    (W000543.transfer W000543.sign)
    (W000544.transfer W000544.sign)
private theorem at5_5 : ∀ k : Band, k ≤ 5 → goal 5 5 k :=
  upto5 (goal 5 5)
    (W000550.transfer W000550.sign)
    (W000551.transfer W000551.sign)
    (W000552.transfer W000552.sign)
    (W000553.transfer W000553.sign)
    (W000554.transfer W000554.sign)
    (W000555.transfer W000555.sign)
private theorem at5 : ∀ j : Band, j ≤ 5 → ∀ k, k ≤ j → goal 5 j k :=
  upto5 (fun j => ∀ k, k ≤ j → goal 5 j k)
    at5_0 at5_1 at5_2 at5_3 at5_4 at5_5

theorem complete : AllFor 0 :=
  fun i j k hj hk =>
    upto5 (fun i => ∀ j, j ≤ i → ∀ k, k ≤ j → goal i j k)
      at0 at1 at2 at3 at4 at5 i ((by decide : ∀ c : Band, c ≤ 5) i) j hj k hk

end Col00
end T17.Anchors.PlainProof
