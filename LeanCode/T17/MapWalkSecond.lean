import T17.MapWalkRoll

/-! Second exclusion stage, covering the exact priority and all stored pairs.
A graph can only be dropped here if the entire search has no possible terminal. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j : Vertex} {n k m w : ℕ} {L : Marks}


def noTerminal : Finish := fun _ _ => 0

def barren (g : Graph) : Bool := !(Nat.beq (roll noTerminal 6 (rootCell g) 1) 0)

theorem fertile {g : Graph} (read : Reads T g p) (ht : A.Envelope 0)
    (path : T.Reverse A k) (hk : k ≤ 6) : barren g = false := by
  by_contra! h
  have c : roll noTerminal 6 (rootCell g) 1 ≠ 0 := fun e => by rw [barren,e] at h;exact h rfl
  have start : Done noTerminal (6-k+k) T p := by
    rw [Nat.sub_add_cancel hk]
    exact ⟨_,_,On.root read,c⟩
  obtain ⟨C,t,hC,hf⟩ := start.descend path (.base ht) (by omega) (by omega)
  have ha : accept noTerminal C.state t ≠ 0 := by
    cases e : 6-k with
    | zero => rw [e] at hf;exact hf
    | succ n => rw [e,roll] at hf;exact foldBits_init hf
  rw [accept,if_neg (fun e => (Nat.blt_eq.mp e).not_ge (top_le hC.grid.toTrueAt 6 ht.1))] at ha
  exact ha rfl

def secondTest (n w a b : ℕ) := allBelow (fun i =>
  !(Nat.beq (slot 1 a i) 1) || (Nat.beq (slot 1 b i) 1) ||
    barren (bigRow (atRow w i))) n

def trimmed (b : HighBlock) (xs ys : List ℕ) : Prop :=
  ∀ i, i < b.rows.length → secondTest b.n (b.rows.getD i 0) (xs.getD i 0) (ys.getD i 0) = true

def OpenBlock (b : HighBlock) (a : List ℕ) (g : Graph) : Prop :=
  ∃ i, i < b.rows.length ∧ ∃ j, j < b.n ∧ slot 1 (a.getD i 0) j = 1 ∧
    g = bigRow (atRow (b.rows.getD i 0) j)

theorem narrow {B : HighBlock} {xs : List ℕ} {g : Graph} (h : Served B xs)
    (hg : B.contains g) (hi : impossible g = false) : OpenBlock B xs g := by
  obtain ⟨w,hw,j,hj,rfl⟩ := hg
  obtain ⟨i,hb,he⟩ := List.mem_iff_getElem.mp hw
  have e : B.rows.getD i 0 = w := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb]; exact he
  have h' := (allBelow_iff _ _).mp (h i hb) j hj
  exact ⟨i,hb,j,hj,Nat.eq_of_beq_eq_true (by simpa only [e,hi,Bool.or_false] using h'),by rw [e]⟩

theorem tighten {B : HighBlock} {xs ys : List ℕ} {g : Graph} (h : trimmed B xs ys)
    (hg : OpenBlock B xs g) (hi : barren g = false) : OpenBlock B ys g := by
  obtain ⟨i,hb,j,hj,e,rfl⟩ := hg
  have h' := (allBelow_iff _ _).mp (h i hb) j hj
  exact ⟨i,hb,j,hj,Nat.eq_of_beq_eq_true (by simpa only [e,hi,Bool.or_false,
    (show (! Nat.beq 1 1) = false by rfl),Bool.false_or] using h'),rfl⟩

def Available (g : Graph) := Pruned g ∧ barren g = false

theorem Reaches.addSecond {ts} (h : Reaches Available ts) : Reaches Pruned ts :=
  fun g hg T p hr A k hk path he => h g ⟨hg,fertile hr he path hk⟩ T p hr A k hk path he

end T17.Maps.Walk
#print axioms T17.Maps.Walk.Reaches.addSecond
