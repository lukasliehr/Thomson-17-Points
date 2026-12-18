import T17.MapWalkPurge
import T17.MapWalkCheap

/-! Initial state of the pruned reverse traversal for a detached subtree.
A past diagonal suffices to recover its four sides if precisely two
common neighbors remain. The existing marks supply the underlying box. -/
noncomputable section
open CAP CAP.Enum T17.Drawing T17.Labels Finset
open scoped Classical
namespace T17.Maps.Walk
namespace Prune

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label}
variable {S : State} {i j a b : Vertex} {n k m w : ℕ} {L : Marks} {C : Cell}

theorem empty_safe : Safe 0 A p := fun _ _ _ => by simp

theorem Safe.union {r : ℕ} (h : Safe w A p) (e : Safe r A p) : Safe (Nat.lor w r) A p :=
  fun i j live => by rw [Nat.lor_eq,Nat.testBit_or,h i j live,e i j live];rfl

def fourAt (d : ℕ) (i : Vertex) :=
  if Nat.beq (slot 5 d i.val) 4 then endpoint i else 0

def foursUp (d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun i r => Nat.lor r (fourAt d (vertex i))

theorem four_safe (h : TrueAt S A p) (i : Vertex) : Safe (fourAt S.deg i) A p := by
  unfold fourAt
  split
  · rename_i hi
    have e : A.degree (p i) = 4 := (h.degAt i).symm.trans (Nat.eq_of_beq_eq_true hi)
    intro a b live
    have hl := live.left
    have hr := live.right
    exact endpoint_ok i a b (by intro ha; rw [ha] at hl; omega)
      (by intro hb; rw [hb] at hr; omega)
  · exact empty_safe

theorem fours_safe (h : TrueAt S A p) (n : ℕ) : Safe (foursUp S.deg n) A p :=
  Nat.rec (motive := fun m => Safe (foursUp S.deg m) A p) empty_safe
    (fun i ih => ih.union (four_safe h (vertex i))) n

def past (S : State) : Marks → ℕ
  | [] => 0
  | z::zs =>
    if Nat.beq (countWord (commonMask S.M z.1 z.2)) 2 then
      Nat.lor (blocked S z.1 z.2) (past S zs)
    else past S zs

theorem past_safe (hs : A.Sphere) (h : TrueAt S A p) (r : Records A p L) :
    Safe (past S L) A p := by
  induction L with
  | nil => exact empty_safe
  | cons z zs ih =>
    have tail : Safe (past S zs) A p := ih (fun a ha => r _ (List.mem_cons_of_mem _ ha))
    rw [past]
    split
    · rename_i htwo
      obtain ⟨u,v,hb⟩ := r z (List.mem_cons_self ..)
      have ha := allowed_of_card hs.toRegular hb
        ((count_common h.toAt z.1 z.2).symm.trans (Nat.eq_of_beq_eq_true htwo))
      have hc : A.Cut (p z.1) u (p z.2) v := ⟨hs,ha⟩
      have ht := update (w := 0) (i := z.1) (j := z.2) hc (Or.inl ⟨rfl,rfl⟩) h empty_safe
      have hh : Safe (blocked S z.1 z.2) A p := by simpa only [Nat.lor_eq,Nat.zero_or] using ht
      exact hh.union tail
    · exact tail

def prior (C : Cell) := Nat.lor (foursUp C.state.deg 17) (past C.state C.marks)
theorem prior_ok (ha : A.Sphere) (hc : On C A p) : Safe (prior C) A p :=
  (fours_safe hc.grid.toTrueAt 17).union (past_safe ha hc.grid.toTrueAt hc.record)

theorem seed {F : Cell → ℕ} (init : ∀ {A : Atlas} {p : Equiv.Perm Vertex} {C : Cell},
    A.Sphere → On C A p → Safe (F C) A p)
    {test : Gate} {f : Finish} {t : ℕ} (ht : test = leanAdmit) (hf : Handles f allFront)
    (run : go test f k C (F C) t ≠ 0) : LocalDone k C := by
  intro T p h A n hk hn path he hex
  cases n with
  | zero =>
    cases path with
    | start =>
      obtain ⟨q,r⟩ := hex
      have hu := here run
      rw [leafCheck,high_eq,if_neg (fun e => (Nat.blt_eq.mp e).not_ge
        (top_le h.grid.toTrueAt 6 he.1))] at hu
      exact ⟨q,r,hf _ _ _ _ h.grid.toTrueAt r he _ hu⟩
  | succ n =>
    have hh : T.Sphere := by
      obtain ⟨B,x,u,y,v,hB,s,_⟩ := peel path
      exact hB.symm ▸ s.sphere_split
    exact verified ht hf run h (init hh h) hk hn path he hex

end Prune
def prime (k : ℕ) (C : Cell) (J : Journal) :=
  !(Nat.beq (Prune.go cheapAdmit (feed J) k C (Prune.prior C) 1) 0)

theorem cheap_exact : cheapAdmit = leanAdmit :=
  funext fun s => funext fun e => funext fun l => funext fun n => cheapAdmit_eq s e l n

theorem prime_ok {k : ℕ} {C : Cell} {J : Journal} (h : prime k C J = true) :
    LocalDone k C :=
  Prune.seed (F := Prune.prior) (fun hs hc => Prune.prior_ok hs hc)
    (t := 1) cheap_exact (feed_ok J) (fun e => by rw [prime,e] at h;contradiction)

end T17.Maps.Walk
#print axioms T17.Maps.Walk.prime_ok
