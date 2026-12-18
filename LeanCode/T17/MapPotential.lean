import T17.MapWheel

/-! A local version of separation by an oriented 4-cycle.
    The potential of a face changes by one precisely across that cycle. -/

noncomputable section
open T17.Counts Matrix
namespace T17.Drawing
variable {E F : Type} {Y : Config} {M : Map E F} {x u y a : Label}

def directed (M : Map E F) (x u : Label) (d : Dart E) : ℝ :=
  (if M.src d = x ∧ target M d = u then 1 else 0) -
  (if M.src d = u ∧ target M d = x then 1 else 0)

def around (M : Map E F) (x u y a : Label) (d : Dart E) : ℝ :=
  directed M x u d + directed M u y d + directed M y a d + directed M a x d

def value (z : E → ℝ) (d : Dart E) : ℝ := if d.1 then -z d.2 else z d.2

variable [DecidableEq E]
def pulse (d : Dart E) (k : E) : ℝ := if k = d.2 then (if d.1 then -1 else 1) else 0

theorem pulse_val (h : Contacts Y M) (d e : Dart E) :
    value (pulse d) e = directed M (M.src d) (target M d) e := by
  have f : (M.src e = M.src d ∧ target M e = target M d) ↔ e = d :=
    ⟨fun p => h.simple e d p.1 p.2, fun eq => by rw [eq]; simp⟩
  have g : (M.src e = target M d ∧ target M e = M.src d) ↔ e = rev d :=
    ⟨fun p => h.simple e _ p.1 (by rw [rev_rev]; exact p.2),
      fun eq => by rw [eq]; simp [target]⟩
  rw [directed,if_congr f rfl rfl,if_congr g rfl rfl]
  rcases d with ⟨b,k⟩
  rcases e with ⟨c,l⟩
  cases b <;> cases c <;> simp [value,pulse,rev] <;> split <;> norm_num

variable [Fintype E]

theorem div_pulse (M : Map E F) (d : Dart E) (v : Label) :
    (grad M.src)ᵀ.mulVecLin (pulse d) v =
    (if M.src d = v then 1 else 0) - (if target M d = v then 1 else 0) := by
  rcases d with ⟨b,k⟩
  cases b <;> simp [pulse, target, rev, Matrix.vecMul, dotProduct,grad, ite_mul] <;> ring

variable [Fintype F] [DecidableEq F]

theorem potential (h : Contacts Y M) (K : Fan M) (hxu : Adj Y x u) (huy : Adj Y u y)
    (hya : Adj Y y a) (hax : Adj Y a x) :
    ∃ p : F → ℝ, ∀ d : Dart E, p (M.face d) - p (M.face (rev d)) = around M x u y a d := by
  obtain ⟨d,dx,du⟩ := (h.edges _ _).mp hxu
  obtain ⟨e,eu,ey⟩ := (h.edges _ _).mp huy
  obtain ⟨f,fy,fa⟩ := (h.edges _ _).mp hya
  obtain ⟨g,ga,gx⟩ := (h.edges _ _).mp hax
  let z := pulse d + pulse e + pulse f + pulse g
  have hd : target M d = u := du
  have he : target M e = y := ey
  have hf : target M f = a := fa
  have hg : target M g = x := gx
  have hv : z ∈ LinearMap.ker (grad M.src)ᵀ.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext v
    simp only [z,map_add,Pi.add_apply,div_pulse,dx,eu,fy,ga,hd,he,hf,hg,Pi.zero_apply]
    ring
  obtain ⟨p,hp⟩ := integrate M K z hv
  refine ⟨p,fun i => ?_⟩
  have t : value z i = around M x u y a i := by
    have add (s t : E → ℝ) : value (s+t) i = value s i + value t i := by
      unfold value; split <;> simp [add_comm]
    simp only [z,add,pulse_val h,dx,eu,fy,ga,hd,he,hf,hg,around]
  rw [← t, ← hp]
  rcases i with ⟨b,k⟩
  cases b <;> simp only [value,rev,grad_apply,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true] <;> ring

omit [DecidableEq E] [Fintype E] [Fintype F] [DecidableEq F] in
theorem at_vertex (M : Map E F) (p : F → ℝ) (w : Label) (b : Dart E → ℝ)
    (he : ∀ d, M.src d = w → p (M.face d) - p (M.face (rev d)) = b d - b (rotate M d))
    (d e : Dart E) (hd : M.src d = w) (hf : M.src e = w) :
    p (M.face d) - b d = p (M.face e) - b e := by
  obtain ⟨n,hn⟩ := M.src_cycle d e (hd.trans hf.symm)
  have h (n : ℕ) : M.src ((rotate M)^[n] d) = w ∧
      p (M.face d) - b d = p (M.face ((rotate M)^[n] d)) - b ((rotate M)^[n] d) := by
    induction n with
    | zero => exact ⟨hd,rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(rotate_src _ _).trans ih.1,ih.2.trans ?_⟩
      have t := he _ ih.1
      have f (i) : M.face (rotate M i) = M.face (rev i) := M.step_face _
      rw [f]
      linarith
  rw [← hn]; exact (h n).2

def Outside (x u y a w : Label) : Prop := w ≠ x ∧ w ≠ u ∧ w ≠ y ∧ w ≠ a

omit [DecidableEq E] [Fintype E] [Fintype F] [DecidableEq F] in
theorem outside_delta {p : F → ℝ} (ht : ∀ d, p (M.face d) - p (M.face (rev d)) = around M x u y a d)
    {w : Label} (hw : Outside x u y a w) {d : Dart E} (hd : M.src d = w) :
    p (M.face d) = p (M.face (rev d)) :=
  sub_eq_zero.mp ((ht d).trans (by
    simp [around,directed,hd,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2]))

omit [DecidableEq E] [Fintype E] [Fintype F] [DecidableEq F] in
theorem outside_const {p : F → ℝ} (ht : ∀ d, p (M.face d) - p (M.face (rev d)) = around M x u y a d)
    {w : Label} (hw : Outside x u y a w) {d e : Dart E} (hd : M.src d = w) (he : M.src e = w) :
    p (M.face d) = p (M.face e) := by
  simpa only [sub_zero] using (at_vertex M p w (fun _ => 0)
    (fun _ hh => by rw [outside_delta ht hw hh]; ring) d e hd he)

end T17.Drawing

