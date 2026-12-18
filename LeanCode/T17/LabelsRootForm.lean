import T17.LabelsPhase

/-! The quadratic part of the ordinary slack is a polynomial in the three
Gram entries. This lemma applies simultaneously to all thirteen orders. -/
namespace T17.Anchors
open T17.Inner Squares Matrix
noncomputable section

variable {w : Witness} {Y : Config} {i j a : I}

theorem pairing_smul (b : Block) (r s : ℝ) (x y : Vec b) :
    pairing b (r • x) (s • y) = (r*s) * pairing b x y := by
  simp only [pairing,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

def twoComponents (b : Block) (p : BlockVectors b) (a u v : I) :=
  pairing b (p.re a u) (p.re a v) + pairing b (p.im a u) (p.im a v)

def rootAt (w : Witness) (Y : Config) (b : Block) (a u v : I) : ℝ :=
  Q (mode w b) (gram Y a u) (gram Y a v) (gram Y u v) *
    pairing b (basis w Y b a u) (basis w Y b a v)

theorem rootAt_eq {aux : I → I → ℂ} {n : V}
    (h : Frame Y a (phases Y i j n aux a)) (ha : admissible Y)
    (d : ℝ) (b : Block) (u v : I) :
    twoComponents b (feature w Y i j n aux d b) a u v = rootAt w Y b a u v :=
  let ζ := phases Y i j n aux a
  let r := mode w b
  let p := feature w Y i j n aux d b
  have re (k : I) : p.re a k = (ζ k^r).re • basis w Y b a k :=
    funext fun _ => mul_comm _ _
  have im (k : I) : p.im a k = (ζ k^r).im • basis w Y b a k :=
    funext fun _ => mul_comm _ _
  show twoComponents b p a u v = _ from by
    rw [twoComponents,re,re,im,im,pairing_smul,pairing_smul,rootAt,h.harmonic ha]
    exact (add_mul _ _ _).symm

theorem all_components (hw : w ∈ witnesses) (p : ∀ b, BlockVectors b) (a u v : I) :
    (fromWitness hw p).terms a u v =
      (w.blocks.map (fun b => twoComponents b (p b) a u v)).sum :=
  let T := fun (b : {b // b ∈ w.blocks}) acc =>
    Squares.add
      (Squares.add (checkedBlock hw b.property (p b.val).re (p b.val).reShift)
        (checkedBlock hw b.property (p b.val).im (p b.val).imShift)) acc
  let f := fun b => twoComponents b (p b) a u v
  have step : ∀ l : List {b // b ∈ w.blocks},
      (l.foldr T Squares.zero).terms a u v = (l.map (fun b => f b.val)).sum := by
    exact List.rec (motive := fun l : List {b // b ∈ w.blocks} =>
      (l.foldr T Squares.zero).terms a u v = (l.map (fun b => f b.val)).sum)
      rfl (fun b _ ih => (congrArg (f b.val + ·) ih).trans (List.sum_cons ..).symm)
  (step w.blocks.attach).trans (congrArg List.sum List.attach_map_val)

def rootForm (w : Witness) (Y : Config) (a u v : I) :=
  (w.blocks.map fun b => rootAt w Y b a u v).sum

theorem root_eq (hw : w ∈ witnesses) (ha : admissible Y)
    {aux : I → I → ℂ} {n : V} (h : Frame Y a (phases Y i j n aux a)) (u v : I) :
    (anchored hw Y i j n aux).terms a u v = rootForm w Y a u v :=
  (all_components hw _ _ _ _).trans
    (congrArg List.sum (List.map_congr_left fun b _ => rootAt_eq h ha _ b u v))

theorem slack_eq (hw : w ∈ witnesses) (ha : admissible Y)
    {aux : I → I → ℂ} (haux : ∀ k, Frame Y k (aux k))
    {ε : ℝ} (hε : ε^2 = 1) (ht : 0 < 1 - gram Y i j ^ 2) :
    slack Y w (anchored hw Y i j (oriented (Y i) (Y j) ε) aux) =
      ordinary Y w (rootForm w Y + Rank.mixedForce Y (force Y w)) :=
  have h : (anchored hw Y i j (oriented (Y i) (Y j) ε) aux).terms = rootForm w Y :=
    funext fun a => funext fun u => funext fun v =>
      root_eq hw ha (all_frames ha hε ht haux a) u v
  congrArg (ordinary Y w) (congrArg (· + Rank.mixedForce Y (force Y w)) h)

end
end T17.Anchors

