import T17.RankSegment

/-!
# Coverage of a rank support curve
The nodes are a finite list. Each segment independently checks its
polynomial and the first and last nodes enclose the full graph domain.
-/
noncomputable section
namespace T17.Rank.Curve

structure Step where
  next : Node
  cuts : List ℕ

structure Chain where
  first : Node
  rest : List Step

def endPt : List Step → Node → Node
  | [], a => a
  | s::l, _ => endPt l s.next

def valid (v : ℕ) : List Step → Node → Bool
  | [], _ => false
  | [s], a => check v a s.next s.cuts
  | s::r::l, a => check v a s.next s.cuts && valid v (r::l) s.next

def allAbove (z m : ℤ) (l : List Step) (a : Node) : Prop :=
  above a z m ∧ ∀ s ∈ l, above s.next z m

theorem valid_sound {v : ℕ} {z m : ℤ} {t : ℝ} :
    ∀ l a, valid v l a = true → allAbove z m l a →
      (a.k:ℝ) ≤ 1024*t → 1024*t ≤ (endPt l a).k → supports v z m t
  | [], _, h, _, _, _ => False.elim (Bool.false_ne_true h)
  | [s], a, h, hp, hl, hu =>
      segment (a := a) (b := s.next) (l := s.cuts) h hl hu hp.1
        (hp.2 s (by simp))
  | s::r::l, a, h, hp, hl, hu =>
      let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      have hnext := hp.2 s (by simp)
      if he : 1024*t ≤ (s.next.k:ℝ) then
        segment (a := a) (b := s.next) (l := s.cuts) h1 hl he hp.1 hnext
      else
        valid_sound (r::l) s.next h2
          ⟨hnext, fun w hw => hp.2 w (List.mem_cons_of_mem _ hw)⟩ (le_of_not_ge he) hu

def covers (v : ℕ) (s : Chain) : Bool :=
  decide (s.first.k*1000*Poly.denom v ≤ Poly.left v*1024) &&
  (decide (Poly.right v*1024 ≤ (endPt s.rest s.first).k*1000) && valid v s.rest s.first)

theorem covers_sound {v : ℕ} {s : Chain} {z m : ℤ} {t : ℝ}
    (hc : covers v s = true) (hd : Poly.domain v t) (hp : allAbove z m s.rest s.first) :
    supports v z m t :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hc
  let ⟨h3,h4⟩ := Bool.and_eq_true_iff.mp h2
  have hD : (0 : ℝ) < Poly.denom v := by unfold Poly.denom; positivity
  have hl : (s.first.k:ℝ)*1000*Poly.denom v ≤ (Poly.left v:ℝ)*1024 :=
    by exact_mod_cast of_decide_eq_true h1
  have hu : (Poly.right v:ℝ)*1024 ≤ ((endPt s.rest s.first).k:ℝ)*1000 :=
    by exact_mod_cast of_decide_eq_true h3
  valid_sound s.rest s.first h4 hp
    (le_of_mul_le_mul_right (by linarith only [hl,hd.1]) hD)
    (by linarith only [hu,hd.2])

end T17.Rank.Curve

