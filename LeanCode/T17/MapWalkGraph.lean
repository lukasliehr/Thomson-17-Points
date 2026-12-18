import T17.MapWalkRoll
import T17.MapRoute

/-! Terminal comparisons may work directly on the packed adjacency matrix.
Every atlas they could be asked to resolve has a graph6 representative. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}

open T17.Maps.Layers (upper_test edge_sym general_slot_bit)
open T17.Maps.Layers.Decode (loc)

def addressTable := 0x2020980c2825020544c37028584e38248182e281c928b6070c0a4744b2e1b41019150ec985d371fc121a158f09a5e37a01220a0d8b07a4e2f9c102925182c382d1f13cc0714124d48b5060745c3f28184e4834a2956cc7068785e4028988e6844aa996ec86c8383e3020948c67442a594eb864b69d60f100c48453321d50c97542e594db763f420211910ca8653b21d30a95d32db8ed7f43c0000

theorem table_inverts : ∀ i j : Vertex, i < j → slot 9 addressTable (loc i j) = addr i j :=
  by decide +kernel

def coded (A : Atlas) (p : Equiv.Perm Vertex) (z : ℕ) :=
  if ∃ i j, i < j ∧ loc i j = z ∧ A.edge (p i) (p j) then 1 else 0

def graph (A : Atlas) (p : Equiv.Perm Vertex) :=
  packSum 1 138 (coded A p)

theorem graph_edge (h : i < j) :
    edge (graph A p) i j = true ↔ A.edge (p i) (p j) := by
  rw [edge,if_pos (Nat.blt_eq.mpr h),upper_test]
  change (graph A p).testBit (loc i j) = true ↔ _
  have e : (slot 1 (graph A p) (loc i j)).testBit 0 = (graph A p).testBit (loc i j) := by
    rw [general_slot_bit (by decide),one_mul,add_zero]
  have b (z) (_ : z < 138) : coded A p z < 2^1 := by unfold coded; split <;> decide
  rw [← e,graph,slot_packSum _ _ _ b _ (show loc i j < 138 by unfold loc;omega)]
  unfold coded
  split
  · rename_i ex
    obtain ⟨a,b,hab,eq,he⟩ := ex
    have inv := table_inverts a b hab
    rw [eq,table_inverts i j h] at inv
    obtain ⟨rfl,rfl⟩ := index_inj _ _ _ _ inv
    exact iff_of_true (by decide) he
  · rename_i ne
    exact iff_of_false (by decide) (fun he => ne ⟨i,j,h,rfl,he⟩)

theorem as_graph (h : A.Regular) (p : Equiv.Perm Vertex) : Reads A (graph A p) p := by
  intro i j
  rcases lt_trichotomy i j with ht|he|ht
  · exact graph_edge ht
  · subst j
    rw [edge]
    exact iff_of_false (by simp [Nat.blt_eq]) (fun e => h.ne e rfl)
  · rw [edge_sym,graph_edge ht]
    exact ⟨fun z => h.rev z,fun z => h.rev z⟩

theorem read_exists {g : Graph} (r : Reads T g p) (path : T.Reverse A n) : ∃ q, Reads A q p := by
  cases path with
  | start => exact ⟨g,r⟩
  | erase s _ _ _ => exact ⟨_,as_graph s.reg p⟩

def Handles (f : Finish) (ts : List Graph) : Prop :=
  ∀ A p S q, TrueAt S A p → Reads A q p → A.Envelope 0 → ∀ t, f S t ≠ 0 → Resolved ts q

theorem works {f : Finish} {ts : List Graph} {g : Graph}
    (hr : Handles f ts) (h : roll f 6 (rootCell g) 1 ≠ 0)
    (read : Reads T g p) (hk : n ≤ 6) (path : T.Reverse A n) (he : A.Envelope 0) :
    ∃ q, Reads A q p ∧ Resolved ts q := by
  have start : Done f (6-n+n) T p := by
    rw [Nat.sub_add_cancel hk]
    exact ⟨_,_,On.root read,h⟩
  obtain ⟨C,t,hC,hf⟩ := start.descend path (.base he) (by omega) (by omega)
  have ht : accept f C.state t ≠ 0 := by
    cases e : 6-n with
    | zero => rw [e] at hf;exact hf
    | succ n => rw [e,roll] at hf;exact foldBits_init hf
  rw [accept,if_neg (fun e => (Nat.blt_eq.mp e).not_ge (top_le hC.grid.toTrueAt 6 he.1))] at ht
  obtain ⟨q,r⟩ := read_exists read path
  exact ⟨q,r,hr A p C.state q hC.grid.toTrueAt r he t ht⟩

end T17.Maps.Walk
