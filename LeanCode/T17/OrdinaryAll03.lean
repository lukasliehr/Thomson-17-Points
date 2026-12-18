import T17.OrdinaryFinite
import T17.OrdinarySign03B00
import T17.OrdinarySign03B01
import T17.OrdinarySign03B02
import T17.OrdinarySign03B03
import T17.OrdinarySign03B04
import T17.OrdinarySign03B05
import T17.OrdinarySign03B06
import T17.OrdinarySign03B07
import T17.OrdinarySign03B08
import T17.LabelsTransfer03

namespace T17.Anchors.PlainProof

namespace Col03
def goal (i j k : Band) := ActiveSign (approx 3) (endpointWitness 3) i j k
private theorem at0_0 : ∀ k : Band, k ≤ 0 → goal 0 0 k :=
  upto0 (goal 0 0)
    (W030000.transfer W030000.sign)
private theorem at0 : ∀ j : Band, j ≤ 0 → ∀ k, k ≤ j → goal 0 j k :=
  upto0 (fun j => ∀ k, k ≤ j → goal 0 j k)
    at0_0
private theorem at1_0 : ∀ k : Band, k ≤ 0 → goal 1 0 k :=
  upto0 (goal 1 0)
    (W030100.transfer W030100.sign)
private theorem at1_1 : ∀ k : Band, k ≤ 1 → goal 1 1 k :=
  upto1 (goal 1 1)
    (W030110.transfer W030110.sign)
    (W030111.transfer W030111.sign)
private theorem at1 : ∀ j : Band, j ≤ 1 → ∀ k, k ≤ j → goal 1 j k :=
  upto1 (fun j => ∀ k, k ≤ j → goal 1 j k)
    at1_0 at1_1
private theorem at2_0 : ∀ k : Band, k ≤ 0 → goal 2 0 k :=
  upto0 (goal 2 0)
    (W030200.transfer W030200.sign)
private theorem at2_1 : ∀ k : Band, k ≤ 1 → goal 2 1 k :=
  upto1 (goal 2 1)
    (W030210.transfer W030210.sign)
    (W030211.transfer W030211.sign)
private theorem at2_2 : ∀ k : Band, k ≤ 2 → goal 2 2 k :=
  upto2 (goal 2 2)
    (W030220.transfer W030220.sign)
    (W030221.transfer W030221.sign)
    (W030222.transfer W030222.sign)
private theorem at2 : ∀ j : Band, j ≤ 2 → ∀ k, k ≤ j → goal 2 j k :=
  upto2 (fun j => ∀ k, k ≤ j → goal 2 j k)
    at2_0 at2_1 at2_2
private theorem at3_0 : ∀ k : Band, k ≤ 0 → goal 3 0 k :=
  upto0 (goal 3 0)
    (W030300.transfer W030300.sign)
private theorem at3_1 : ∀ k : Band, k ≤ 1 → goal 3 1 k :=
  upto1 (goal 3 1)
    (W030310.transfer W030310.sign)
    (W030311.transfer W030311.sign)
private theorem at3_2 : ∀ k : Band, k ≤ 2 → goal 3 2 k :=
  upto2 (goal 3 2)
    (W030320.transfer W030320.sign)
    (W030321.transfer W030321.sign)
    (W030322.transfer W030322.sign)
private theorem at3_3 : ∀ k : Band, k ≤ 3 → goal 3 3 k :=
  upto3 (goal 3 3)
    (W030330.transfer W030330.sign)
    (W030331.transfer W030331.sign)
    (W030332.transfer W030332.sign)
    (W030333.transfer W030333.sign)
private theorem at3 : ∀ j : Band, j ≤ 3 → ∀ k, k ≤ j → goal 3 j k :=
  upto3 (fun j => ∀ k, k ≤ j → goal 3 j k)
    at3_0 at3_1 at3_2 at3_3
private theorem at4_0 : ∀ k : Band, k ≤ 0 → goal 4 0 k :=
  upto0 (goal 4 0)
    (W030400.transfer W030400.sign)
private theorem at4_1 : ∀ k : Band, k ≤ 1 → goal 4 1 k :=
  upto1 (goal 4 1)
    (W030410.transfer W030410.sign)
    (W030411.transfer W030411.sign)
private theorem at4_2 : ∀ k : Band, k ≤ 2 → goal 4 2 k :=
  upto2 (goal 4 2)
    (W030420.transfer W030420.sign)
    (W030421.transfer W030421.sign)
    (W030422.transfer W030422.sign)
private theorem at4_3 : ∀ k : Band, k ≤ 3 → goal 4 3 k :=
  upto3 (goal 4 3)
    (W030430.transfer W030430.sign)
    (W030431.transfer W030431.sign)
    (W030432.transfer W030432.sign)
    (W030433.transfer W030433.sign)
private theorem at4_4 : ∀ k : Band, k ≤ 4 → goal 4 4 k :=
  upto4 (goal 4 4)
    (W030440.transfer W030440.sign)
    (W030441.transfer W030441.sign)
    (W030442.transfer W030442.sign)
    (W030443.transfer W030443.sign)
    (W030444.transfer W030444.sign)
private theorem at4 : ∀ j : Band, j ≤ 4 → ∀ k, k ≤ j → goal 4 j k :=
  upto4 (fun j => ∀ k, k ≤ j → goal 4 j k)
    at4_0 at4_1 at4_2 at4_3 at4_4
private theorem at5_0 : ∀ k : Band, k ≤ 0 → goal 5 0 k :=
  upto0 (goal 5 0)
    (W030500.transfer W030500.sign)
private theorem at5_1 : ∀ k : Band, k ≤ 1 → goal 5 1 k :=
  upto1 (goal 5 1)
    (W030510.transfer W030510.sign)
    (W030511.transfer W030511.sign)
private theorem at5_2 : ∀ k : Band, k ≤ 2 → goal 5 2 k :=
  upto2 (goal 5 2)
    (W030520.transfer W030520.sign)
    (W030521.transfer W030521.sign)
    (W030522.transfer W030522.sign)
private theorem at5_3 : ∀ k : Band, k ≤ 3 → goal 5 3 k :=
  upto3 (goal 5 3)
    (W030530.transfer W030530.sign)
    (W030531.transfer W030531.sign)
    (W030532.transfer W030532.sign)
    (W030533.transfer W030533.sign)
private theorem at5_4 : ∀ k : Band, k ≤ 4 → goal 5 4 k :=
  upto4 (goal 5 4)
    (W030540.transfer W030540.sign)
    (W030541.transfer W030541.sign)
    (W030542.transfer W030542.sign)
    (W030543.transfer W030543.sign)
    (W030544.transfer W030544.sign)
private theorem at5_5 : ∀ k : Band, k ≤ 5 → goal 5 5 k :=
  upto5 (goal 5 5)
    (W030550.transfer W030550.sign)
    (W030551.transfer W030551.sign)
    (W030552.transfer W030552.sign)
    (W030553.transfer W030553.sign)
    (W030554.transfer W030554.sign)
    (W030555.transfer W030555.sign)
private theorem at5 : ∀ j : Band, j ≤ 5 → ∀ k, k ≤ j → goal 5 j k :=
  upto5 (fun j => ∀ k, k ≤ j → goal 5 j k)
    at5_0 at5_1 at5_2 at5_3 at5_4 at5_5

theorem complete : AllFor 3 :=
  fun i j k hj hk =>
    upto5 (fun i => ∀ j, j ≤ i → ∀ k, k ≤ j → goal i j k)
      at0 at1 at2 at3 at4 at5 i ((by decide : ∀ c : Band, c ≤ 5) i) j hj k hk

end Col03
end T17.Anchors.PlainProof
