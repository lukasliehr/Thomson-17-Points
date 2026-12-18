import T17.GroupBalance

/-! C17. Stack-depth verification across fragment boundaries.
The two children of a fork partition the remaining stack. The child numbered
zero takes the top of the stack, as in the full checker in T17.Trees. -/
namespace T17.Grouped

inductive Forest where
  | stop (f : Fragment)
  | next (f : Fragment) (child : Forest)
  | fork (f : Fragment) (l r : Forest)

structure Counts where
  parts : ℕ
  nodes : ℕ
  prices : ℕ
  stops : ℕ
  deriving DecidableEq

def plus (s t : Counts) : Counts :=
  ⟨s.parts+t.parts, s.nodes+t.nodes, s.prices+t.prices, s.stops+t.stops⟩

def localStats (f : Fragment) (src : ℕ) : Counts :=
  ⟨1, f.n, terminal f src - f.exceptions.length, f.exceptions.length⟩

def statsFrom : Forest → ℕ → Counts
  | .stop f, s => localStats f s
  | .next f c, s => plus (localStats f s) (statsFrom c f.exitSize)
  | .fork f l r, s =>
    let j := Trees.cut f.exitSize
    plus (localStats f s) (plus (statsFrom l (f.exitSize-j)) (statsFrom r j))

def stats (p : Forest) : Counts := statsFrom p 1

def legal : Forest → ℕ → Bool
  | .stop f, s => valid f s && Nat.beq f.exitSize 0
  | .next f c, s => valid f s && Nat.ble 1 f.exitSize && legal c f.exitSize
  | .fork f l r, s =>
    let j := Trees.cut f.exitSize
    valid f s && Nat.blt j f.exitSize && legal l (f.exitSize-j) && legal r j

def check (p : Forest) (s : ℕ) (result : Counts) : Bool :=
  legal p s && decide (statsFrom p s = result)

inductive Closed : Forest → ℕ → Prop where
  | stop {f s} : Balanced f s → f.exitSize = 0 → Closed (.stop f) s
  | next {f s c} : Balanced f s → 0 < f.exitSize →
      Closed c f.exitSize → Closed (.next f c) s
  | fork {f s l r} : Balanced f s → Trees.cut f.exitSize < f.exitSize →
      Closed l (f.exitSize - Trees.cut f.exitSize) → Closed r (Trees.cut f.exitSize) →
      Closed (.fork f l r) s

theorem legal_sound : ∀ p s, legal p s = true → Closed p s
  | .stop f, s, h =>
    have he : (valid f s && Nat.beq f.exitSize 0) = true := h
    let ⟨a,b⟩ := Bool.and_eq_true_iff.mp he
    .stop (balanced a) (Nat.eq_of_beq_eq_true b)
  | .next f c, s, h =>
    have he : (valid f s && Nat.ble 1 f.exitSize && legal c f.exitSize) = true := h
    let ⟨a,b⟩ := Bool.and_eq_true_iff.mp he
    let ⟨k,l⟩ := Bool.and_eq_true_iff.mp a
    .next (balanced k) (show 1 ≤ f.exitSize by simpa only [Nat.ble_eq] using l) (legal_sound _ _ b)
  | .fork f l r, s, h =>
    let j := Trees.cut f.exitSize
    have he : (valid f s && Nat.blt j f.exitSize && legal l (f.exitSize-j) && legal r j) = true := h
    let ⟨a,b⟩ := Bool.and_eq_true_iff.mp he
    let ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
    let ⟨k,t⟩ := Bool.and_eq_true_iff.mp c
    .fork (balanced k) (by simpa only [Nat.blt_eq] using t)
      (legal_sound _ _ d) (legal_sound _ _ b)

theorem check_sound {p s res} (h : check p s res = true) :
    Closed p s ∧ statsFrom p s = res :=
  let ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  ⟨legal_sound _ _ a, of_decide_eq_true b⟩

/-- Counts from the balanced trees are counts of actual split flags,
independent of any digest or total written by the search program. -/
def actual (f : Fragment) : Counts :=
  ⟨1, f.n, (prices f).card, f.exceptions.length⟩

def observed : Forest → Counts
  | .stop f => actual f
  | .next f c => plus (actual f) (observed c)
  | .fork f l r => plus (actual f) (plus (observed l) (observed r))

theorem Balanced.local_eq {f : Fragment} {s : ℕ} (h : Balanced f s) :
    localStats f s = actual f := by rw [localStats, h.price_count, actual]

theorem Closed.stats_eq {p : Forest} {s : ℕ} (hc : Closed p s) :
    statsFrom p s = observed p := by
  induction hc with
  | stop h _ => exact h.local_eq
  | next h _ _ e => exact congrArg₂ plus h.local_eq e
  | fork h _ _ _ e₀ e₁ => exact congrArg₂ plus h.local_eq (congrArg₂ plus e₀ e₁)

end T17.Grouped
#print axioms T17.Grouped.Closed.stats_eq

