import T17.MapWalkIndex

/-! Each regular node consumes one entry in a stream. Two bits select
one of three integer tables or a full graph comparison. Tags and payloads
are proposals. There is no external acceptance condition. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


abbrev Price := State → ℕ → Bool

def SafePrice (P : Price) : Prop :=
  ∀ S A p q k, TrueAt S A p → Reads A q p → A.Envelope 0 → P S k = true → Excluded q

def readCut (w : ℕ) : Cut :=
  ⟨vertex (slot 5 w 0),vertex (slot 5 w 1),vertex (slot 5 w 2),vertex (slot 5 w 3),
    Nat.shiftRight w 20⟩

def outcome (P : Price) (S : State) (w : ℕ) :=
  let k := Nat.land w 3
  if Nat.blt k 3 then P S k
  else if Nat.beq (Nat.land w 7) 7 then cutPass S.M (readCut (Nat.shiftRight w 3))
  else image fullIndex S.M (Nat.land (Nat.shiftRight w 3) 4194303) (Nat.shiftRight w 25)

def dispatch (P : Price) (lookup : ℕ → ℕ) : Finish :=
  fun S t => if outcome P S (lookup (Nat.sub t 1)) then Nat.add t 1 else 0

theorem dispatch_ok {P : Price} (hp : SafePrice P) (fetch : ℕ → ℕ) :
    Handles (dispatch P fetch) allFront := by
  intro A p S q hs read env t h
  unfold dispatch at h
  split at h
  · rename_i a
    unfold outcome at a
    dsimp only at a
    split at a
    · exact Or.inr (Or.inl (hp S A p q _ hs read env a))
    · split at a
      · exact Or.inr (Or.inr (Or.inl (cutPass_ok hs.toAt read a)))
      · have m := image_ok hs.toAt read a
        rw [index_correct] at m
        exact Or.inr (Or.inr (Or.inr m))
  · exact (h rfl).elim

inductive Journal where
  | small (prices : ℕ)
  | batch (codes payloads : ℕ)
  | split (pivot : ℕ) (a b : Journal)

def Journal.lookup : Journal → ℕ → ℕ
  | .small prices,t => slot 2 prices t
  | .batch codes payloads,t =>
    let p := slot 10 codes t
    let k := Nat.land p 3
    if Nat.blt k 3 then k else
      Nat.add 3 (Nat.shiftLeft (slot 168 payloads (Nat.shiftRight p 2)) 2)
  | .split k a b,t => if Nat.blt t k then a.lookup t else b.lookup (Nat.sub t k)

def replay (P : Price) (g : Graph) (j : Journal) :=
  !(Nat.beq (roll (dispatch P j.lookup) 6 (rootCell g) 1) 0)

def Covered (g : Graph) : Prop :=
  ∀ T p, Reads T g p → ∀ (A : Atlas) k, k ≤ 6 → T.Reverse A k → A.Envelope 0 →
    ∃ q, Reads A q p ∧ Resolved allFront q

theorem cover {P : Price} (hp : SafePrice P) {g : Graph} {j : Journal}
    (h : replay P g j = true) : Covered g := by
  have t : roll (dispatch P j.lookup) 6 (rootCell g) 1 ≠ 0 := fun e => by
    rw [replay,e] at h
    contradiction
  exact fun _ _ r _ _ hk path he => works (dispatch_ok hp _) t r hk path he

end T17.Maps.Walk
#print axioms T17.Maps.Walk.cover
