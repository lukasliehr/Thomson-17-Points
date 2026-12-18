import T17.MapTraversal

/-! C09. Verification of the split layers starting at the octahedron.
    Link permutations and matrix coincidences are witnesses.  Every legal
    pair of non-consecutive positions in the certified link is checked. -/

noncomputable section
open CAP.Enum T17.Labels
namespace T17.Maps.Layers

structure Reply where
  s : Nat
  r : Nat
  idx : Nat
  perm : Code

structure Ring where
  d : Nat
  order : Code
  replies : List Reply

structure Row where
  g : Graph
  rings : List Ring

def octahedral (i j : Vertex) : Bool :=
  Nat.blt i.val 6 && Nat.blt j.val 6 && !(Nat.beq (i.val / 2) (j.val / 2))

def pos (R : Ring) (i : Vertex) := (applyCode R.order.rev i).val

def cycles (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  R.order.valid && Nat.ble 4 R.d && Nat.blt R.d n &&
  allV (fun j => (edge q i (R.order.fn j) == Nat.blt j.val R.d)) &&
  allBelow (fun j => edge q (R.order.fn (vertex j))
    (R.order.fn (vertex ((j+1)%R.d)))) R.d

def legal (R : Ring) (s r : Nat) : Bool :=
  Nat.ble (s+2) r && !((s == 0) && (r+1 == R.d))

def newEdge (q : Graph) (n : Nat) (i : Vertex) (R : Ring) (s r : Nat)
    (a b : Vertex) : Bool :=
  let near := fun z => (z == i) || (Nat.ble s (pos R z) && Nat.ble (pos R z) r)
  let move := fun z => Nat.blt s (pos R z) && Nat.blt (pos R z) r
  if a.val == n then near b
  else if b.val == n then near a
  else edge q a b && !(((a == i) && move b) || ((b == i) && move a))

def eligible (n : Nat) (edge : Vertex → Vertex → Bool) :=
  if Nat.beq n 16 then
    let d := fun i => sumV fun j => (edge i j).toNat
    allV (fun i => Nat.ble (d i) 12) &&
      Nat.ble (sumV fun i => (d i == 4).toNat) 8 &&
      Nat.ble (sumV fun i => d i - 6) 12
  else true

def response (targets : List Graph) (q : Graph) (n : Nat) (i : Vertex)
    (R : Ring) (s r : Nat) (a : Reply) : Bool :=
  (s == a.s) && (r == a.r) && a.perm.valid &&
    (match targets[a.idx]? with
    | none => false
    | some t => allPairs (fun u v => newEdge q n i R s r u v ==
         edge t (a.perm.fn u) (a.perm.fn v)))

def allSplits (targets : List Graph) (q : Graph) (n : Nat) (i : Vertex) (R : Ring) : Bool :=
  cycles q n i R && allBelow (fun r => allBelow (fun s =>
    !legal R s r || !eligible n (newEdge q n i R s r) ||
      R.replies.any (response targets q n i R s r)) r) R.d

def checkRow (targets : List Graph) (n : Nat) (r : Row) : Bool :=
  allBelow (fun i => match r.rings[i]? with
    | none => false
    | some R => allSplits targets r.g n (vertex i) R) n

def level (n : Nat) (src : List Row) (dst : List Graph) :=
  allList (checkRow dst n) src

theorem allSplits_sound {targets : List Graph} {q : Graph} {n : Nat} {i : Vertex}
    {R : Ring} (h : allSplits targets q n i R = true) {s r : ℕ}
    (hs : s+2 ≤ r) (hr : r < R.d) (hne : ¬ (s = 0 ∧ r+1 = R.d))
    (hc : eligible n (newEdge q n i R s r) = true) :
    ∃ t ∈ targets, ∃ p : Equiv.Perm Vertex,
      ∀ u v, newEdge q n i R s r u v = edge t (p u) (p v) := by
  have x := (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp h).2 r hr
  have y := (allBelow_iff _ _).mp x s (by omega)
  have e : legal R s r = true := by simp [legal,Nat.ble_eq,hs]; omega
  simp only [hc,e,Bool.not_true,Bool.false_or,List.any_eq_true] at y
  obtain ⟨a,_,ha⟩ := y
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ha
  have hp := (Bool.and_eq_true_iff.mp h₁).2
  split at h₂
  · contradiction
  · rename_i t he
    exact ⟨t,List.mem_of_getElem? he,a.perm.perm hp,fun u v => eq_of_beq (allPairs_sound h₂ u v)⟩

def Exhausts (n : Nat) (src dst : List Graph) : Prop :=
  ∀ q ∈ src, ∀ i : Vertex, i.val < n →
    ∃ (R : Ring) (p : Equiv.Perm Vertex), 4 ≤ R.d ∧ R.d < n ∧
      (∀ j : Vertex, p j = R.order.fn j) ∧
      (∀ j : Vertex, edge q i (p j) = true ↔ j.val < R.d) ∧
      (∀ j < R.d, edge q (p (vertex j)) (p (vertex ((j+1)%R.d))) = true) ∧
      ∀ s r, s+2 ≤ r → r < R.d → ¬(s = 0 ∧ r+1 = R.d) →
        eligible n (newEdge q n i R s r) = true →
        ∃ t ∈ dst, ∃ m : Equiv.Perm Vertex,
          ∀ u v, newEdge q n i R s r u v = edge t (m u) (m v)

theorem level_sound {n : Nat} {src : List Row} {dst : List Graph}
    (h : level n src dst = true) : Exhausts n (src.map Row.g) dst := by
  intro q hq i hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  have t := (allList_iff _ _).mp h r hr
  have e := (allBelow_iff _ _).mp t i.val hi
  rw [show vertex i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at e
  split at e
  · contradiction
  · rename_i R he
    have c := (Bool.and_eq_true_iff.mp e).1
    simp only [cycles,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at c
    obtain ⟨⟨⟨⟨hp,hlo⟩,hhi⟩,adj⟩,link⟩ := c
    refine ⟨R,R.order.perm hp,hlo,hhi,fun _ => rfl,?_,(allBelow_iff _ _).mp link,?_⟩
    · intro j
      change edge _ _ (R.order.fn j) = true ↔ _
      rw [eq_of_beq (allV_sound adj j),Nat.blt_eq]
    · exact fun _ _ hs hr hne hc => allSplits_sound e hs hr hne hc

end T17.Maps.Layers

