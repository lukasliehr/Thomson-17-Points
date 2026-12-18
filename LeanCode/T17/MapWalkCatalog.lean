import T17.MapWalkGraph

/-! Balanced access to the 2,399,639 C09 targets. The supplied subtree pivots
can affect which record is selected. A successful hit always names a member
of the original frontier, independently of the pivots and leaf offsets. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}

open T17.Screen5

inductive Catalog where
  | leaf (base : ℕ) (packets : List (ℕ × ℕ))
  | fork (pivot : ℕ) (left right : Catalog)

def Catalog.packets : Catalog → List (ℕ × ℕ)
  | .leaf _ blocks => blocks
  | .fork _ a b => a.packets ++ b.packets

def Catalog.seek : Catalog → ℕ → Option ℕ
  | .leaf base blocks, j =>
    let a := Nat.sub j base
    match blocks[Nat.div a 96]? with
    | none => none
    | some (r,w) =>
      let b := Nat.mod a 96
      if Nat.blt b r then some (slot 144 w b) else none
  | .fork k a b,j => if Nat.blt j k then a.seek j else b.seek j

theorem Catalog.seek_mem (c : Catalog) {j q : ℕ} (h : c.seek j = some q) :
    q ∈ keysOf c.packets := by
  induction c with
  | leaf base blocks =>
    rw [Catalog.seek] at h
    dsimp only at h
    split at h
    · contradiction
    · rename_i r w e
      split at h
      · rename_i b
        exact List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? e,
          List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.blt_eq.mp b),Option.some.inj h⟩⟩
      · contradiction
  | fork k a b left right =>
    rw [Catalog.packets,keys_append,List.mem_append]
    rw [Catalog.seek] at h
    split at h
    · exact Or.inl (left h)
    · exact Or.inr (right h)

open T17.Maps.Layers (passes switches route route_perm)

def image (c : Catalog) (M j code : ℕ) : Bool :=
  match c.seek j with
  | none => false
  | some q =>
    passes switches code && Nat.beq M (route switches code (Layers.Decode.decode q))

theorem At.adj {q : Graph} (h : At A p m) (read : Reads A q p) (i j : Vertex) :
    m.testBit (addr i j) = edge q i j :=
  Bool.eq_iff_iff.mpr ((h.read i j).trans (read i j).symm)

theorem image_ok {q j code : ℕ} {c : Catalog} (h : At A p m)
    (read : Reads A q p) (ok : image c m j code = true) :
    Match (keysOf c.packets) q := by
  unfold image at ok
  split at ok
  · contradiction
  · rename_i a ha
    obtain ⟨check,eq⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨f,hf⟩ := route_perm switches code (Layers.Decode.decode a) check
    exact ⟨a,c.seek_mem ha,f,fun i j => ((h.adj read i j).symm.trans
      (congrArg (fun z : ℕ => z.testBit (addr i j)) (Nat.eq_of_beq_eq_true eq))).trans
        ((hf i j).trans (decoded a _ _))⟩

def cutPass (M : ℕ) (c : Cut) : Bool :=
  (c.u != c.v) && apart c.u c.v c.i && apart c.u c.v c.j &&
  (side c.set c.i != side c.set c.j) &&
  allPairs fun i j => !(apart c.u c.v i && apart c.u c.v j && adjacent M i j) ||
    (side c.set i == side c.set j)

theorem cutPass_ok {q : Graph} {c : Cut} (h : At A p m)
    (read : Reads A q p) (ok : cutPass m c = true) : ¬Three q := by
  apply cut_sound (c := c)
  simpa only [cutPass,cutOK,adjacent_eq,h.adj read] using ok

end T17.Maps.Walk
