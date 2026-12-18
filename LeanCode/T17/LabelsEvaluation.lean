import T17.LabelsRootForm
import T17.LabelsTests

/-! Fixed C08 tests. Endpoint choice, normal signs, the two possible
positions of the smaller radius and the unique neighbour condition
are accounted for in the reduction to these tests. -/
namespace T17.Anchors
open T17.Inner T17.Labels T17.Labels.Many Separation
open scoped RealInnerProductSpace
noncomputable section

def endpoints : List ℤ := [-23,-22,-21,-20,-19,-18,-17,-14,55,56,25]

theorem endpoints_mem : ∀ p ∈ bands, p.1 ∈ endpoints ∧ p.2 ∈ endpoints := by decide +kernel

theorem hasWitness {e : ℤ} (he : e ∈ endpoints) :
    ∃ w ∈ witnesses, w.endpoint = e :=
  List.mem_map.mp (show e ∈ witnesses.map Witness.endpoint from inventory.1.symm ▸ he)

def data {e : ℤ} (he : e ∈ endpoints) : Witness := Classical.choose (hasWitness he)

theorem data_spec {e : ℤ} (he : e ∈ endpoints) :
    data he ∈ witnesses ∧ (data he).endpoint = e :=
  Classical.choose_spec (hasWitness he)

theorem endpoint_range : ∀ p ∈ bands, (-100:ℤ) < p.1 ∧ p.2 < 100 := by decide +kernel

theorem radius_pos {t : ℝ} (hl : -1 < t) (hh : t < 1) : 0 < 1-t^2 :=
  sub_pos.mpr (by simpa only [one_pow] using sq_lt_sq' hl hh)

theorem band_pos {b : ℤ × ℤ} (hb : b ∈ bands) {t : ℝ} (hl : atHundred b.1 ≤ t)
    (hh : t ≤ atHundred b.2) : 0 < 1-t^2 :=
  let h := endpoint_range b hb
  have h1 : (-100:ℝ) < b.1 := by exact_mod_cast h.1
  have h2 : (b.2:ℝ) < 100 := by exact_mod_cast h.2
  radius_pos
    ((by linarith only [h1] : (-1:ℝ) < (b.1:ℝ)/100).trans_le hl)
    (hh.trans_lt (by linarith only [h2] : (b.2:ℝ)/100 < 1))

/-- All eleven ordinary polynomial slacks, at the actual 680 triples. -/
def OrdinaryCheck (Y : Config) : Prop :=
  ∀ w ∈ witnesses, ∀ i j k, i < j → j < k →
    0 ≤ ordinary Y w (rootForm w Y + Rank.mixedForce Y (force Y w)) i j k

variable {Y : Config} {s : Nat} {i j c : I} {e : ℤ}

def auxFrame (ha : admissible Y) := Classical.choose (aux_exists Y ha)

def inputs (ha : admissible Y) (h : OrdinaryCheck Y)
    (he : e ∈ endpoints) (ht : 0 < 1 - gram Y i j ^ 2)
    {ε : ℝ} (hε : ε^2 = 1) : Inputs Y i j e where
  w := data he
  member := (data_spec he).1
  atPosition := (data_spec he).2
  normal := oriented (Y i) (Y j) ε
  aux := auxFrame ha
  ordinaryOK := by
    simpa only [Nonneg,auxFrame,
      slack_eq (data_spec he).1 ha (Classical.choose_spec (aux_exists Y ha)) hε ht]
      using h _ (data_spec he).1

def matrices (ha : admissible Y) (he : e ∈ endpoints) (i j : I) (ε : ℝ) :=
  anchored (data_spec he).1 Y i j (oriented (Y i) (Y j) ε) (auxFrame ha)

def markedZero (ha : admissible Y) (he : e ∈ endpoints) (i j : I) :=
  marked Y (data he) (matrices ha he i j 1) i j (usual (data he) Y i j)

theorem oneAt : (25:ℤ) ∈ endpoints := by decide +kernel

def markedOne (ha : admissible Y) (i j c : I) :=
  let ε := chooseSign (Y i) (Y j) (Y c)
  let n := oriented (Y i) (Y j) ε
  marked Y (data oneAt) (matrices ha oneAt i j ε) i j (extra (data oneAt) Y i j c n)

def ZeroMarkedCheck (Y : Config) (ha : admissible Y) : Prop :=
  ∀ i j, i ≠ j → ∀ b, ∀ hb : b ∈ bands,
    atHundred b.1 ≤ gram Y i j → gram Y i j ≤ atHundred b.2 →
    ∀ k ∈ others i j, gram Y i k ≤ 33/100 ∨ gram Y j k ≤ 33/100 →
    0 ≤ (atHundred b.2 - gram Y i j) * markedZero ha (endpoints_mem b hb).1 i j k +
      (gram Y i j - atHundred b.1) * markedZero ha (endpoints_mem b hb).2 i j k

def OneMarkedCheck (Y : Config) (ha : admissible Y) : Prop :=
  ∀ i j c, i ≠ j → c ∈ others i j → 25/100 ≤ gram Y i j → gram Y i j ≤ 295/1000 →
    33/100 ≤ gram Y i c → 33/100 ≤ gram Y j c →
    ∀ k ∈ others i j, (k = c ∨ gram Y i k ≤ 33/100 ∨ gram Y j k ≤ 33/100) →
      0 ≤ markedOne ha i j c k

end
end T17.Anchors

