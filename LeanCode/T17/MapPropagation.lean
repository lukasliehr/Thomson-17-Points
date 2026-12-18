import T17.MapTransfer
import T17.MapStart

/-! C09 + A12.  A checked recursion starting from a triangulation covers
    the reverse path of every minimum-score completion, including ties. -/
noncomputable section
open T17.Labels T17.Drawing
open scoped Classical
namespace T17.Maps

def Checked (ts : List Graph) (n : ℕ) (A : Atlas) (p : Equiv.Perm Vertex) :=
  ∃ g m t, Reads A g p ∧ Records A p m ∧ check ts n g m t = true

variable {A T : Atlas} {p : Equiv.Perm Vertex} {x u y v : Label} {n k : ℕ} {ts : List Graph}

theorem Checked.undo (s : A.Cut x u y v) (min : A.Least x y) (env : A.Envelope n)
    (h : Checked ts (n+1) (A.split x u y v) p) : Checked ts n A p := by
  obtain ⟨g,m,t,read,marks,ok⟩ := h
  obtain ⟨c,w,joinsC,hc,left⟩ := branch ok (need_split s read)
  have del := ends_of_joins joinsC
  have alt := alt_ends s read del hc
  have ne : ¬edge g c.alt.1 c.alt.2 = true := by
    rw [read]
    have z := s.can_delete.2.2.2.2
    rcases alt with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]; exact z
    · rw [a,b]; exact fun e => z (s.rev e)
  obtain ⟨hr,child⟩ := left.resolve_left ne
  have read' := step_down s read del hr
  have marks' := carry_marks s marks del alt
  have ch : chosen n c m = true :=
    Bool.and_eq_true_iff.mpr ⟨read'.budget env,read'.selected s.reg (del.least min) marks'⟩
  exact ⟨c.child,c.extend m,w,read',marks',child ch⟩

theorem Checked.descend (path : T.Reverse A k) (env : A.Envelope n)
    (h : Checked ts (n+k) T p) : Checked ts n A p := by
  induction path generalizing n with
  | start => exact h
  | @erase A x u y v k s hm _ _ ih =>
    rw [show n+(k+1) = n+1+k by omega] at h
    exact Checked.undo s hm env (ih (s.bounds env) h)

theorem Checked.terminal (h : Checked ts n A p) :
    ∃ g, Reads A g p ∧ Resolved ts g :=
  let ⟨g,_,_,hr,_,hc⟩ := h
  ⟨g,hr,check_here hc⟩

theorem cap_reverse {g : Graph} {t : Proof} (h : check ts (n+k) g [] t = true)
    (read : Reads T g p) (path : T.Reverse A k) (env : A.Envelope n) :
    ∃ q, Reads A q p ∧ Resolved ts q :=
  Checked.terminal (Checked.descend path env
    ⟨g,[],t,read,by simp [Records],h⟩)

end T17.Maps
#print axioms T17.Maps.cap_reverse

