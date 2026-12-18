import T17.LabelsOrdinary

/-! Expansion of the marked affine score into two anchor contributions
plus a constant. All nonanchor shifts are zero. -/
namespace T17.Anchors.Local
open T17.Inner Squares Separation Finset
noncomputable section

variable {w : Witness} {Y : Config} {i j k : I}

def J (b : Block) (p e : Vec b) := pairing b p e + pairing b e p

def affineAt (b : Block) (v : BlockVectors b) (a k : I) :=
  J b (v.re a k) (v.reShift a) + J b (v.im a k) (v.imShift a)

def normAt (b : Block) (v : BlockVectors b) (a : I) :=
  pairing b (v.reShift a) (v.reShift a) + pairing b (v.imShift a) (v.imShift a)

theorem all_affine (hw : w ∈ witnesses) (p : ∀ b, BlockVectors b) (k : I) :
    (fromWitness hw p).linear k =
      (w.blocks.map (fun b => ∑ a, affineAt b (p b) a k)).sum :=
  let F := fun (b : {b // b ∈ w.blocks}) acc =>
    Squares.add
      (Squares.add (checkedBlock hw b.property (p b.val).re (p b.val).reShift)
        (checkedBlock hw b.property (p b.val).im (p b.val).imShift)) acc
  let f := fun b => ∑ a, affineAt b (p b) a k
  have step : ∀ l : List {b // b ∈ w.blocks},
      (l.foldr F Squares.zero).linear k = (l.map (fun b => f b.val)).sum :=
    List.rec (motive := fun l : List {b // b ∈ w.blocks} =>
      (l.foldr F Squares.zero).linear k = (l.map (fun b => f b.val)).sum)
      rfl (fun b _ ih =>
        have ha :
            (∑ a, J b.val ((p b.val).re a k) ((p b.val).reShift a)) +
            (∑ a, J b.val ((p b.val).im a k) ((p b.val).imShift a)) = f b.val := by
          simp only [f,affineAt,sum_add_distrib]
        (congrArg₂ (· + ·) ha ih).trans (List.sum_cons ..).symm)
  (step w.blocks.attach).trans (congrArg List.sum List.attach_map_val)

theorem all_cost (hw : w ∈ witnesses) (p : ∀ b, BlockVectors b) :
    (fromWitness hw p).cost =
      (w.blocks.map (fun b => ∑ a, normAt b (p b) a)).sum :=
  let F := fun (b : {b // b ∈ w.blocks}) acc =>
    Squares.add
      (Squares.add (checkedBlock hw b.property (p b.val).re (p b.val).reShift)
        (checkedBlock hw b.property (p b.val).im (p b.val).imShift)) acc
  let f := fun b => ∑ a, normAt b (p b) a
  have step : ∀ l : List {b // b ∈ w.blocks},
      (l.foldr F Squares.zero).cost = (l.map (fun b => f b.val)).sum :=
    List.rec (motive := fun l : List {b // b ∈ w.blocks} =>
      (l.foldr F Squares.zero).cost = (l.map (fun b => f b.val)).sum)
      rfl (fun b _ ih =>
        have ha :
            (∑ a, pairing b.val ((p b.val).reShift a) ((p b.val).reShift a)) +
            (∑ a, pairing b.val ((p b.val).imShift a) ((p b.val).imShift a)) = f b.val := by
          simp only [f,normAt,sum_add_distrib]
        (congrArg₂ (· + ·) ha ih).trans (List.sum_cons ..).symm)
  (step w.blocks.attach).trans (congrArg List.sum List.attach_map_val)

theorem two_anchors (hij : i ≠ j) (f : I → ℝ) (h : ∀ a, a ≠ i → a ≠ j → f a = 0) :
    ∑ a, f a = f i + f j :=
  have he : ∑ a ∈ others i j, f a = 0 :=
    sum_eq_zero fun a ha => h a (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1
  by linarith only [he,sum_anchors hij f]

theorem inactive (w : Witness) (Y : Config) (b : Block) {a : I}
    (hi : a ≠ i) (hj : a ≠ j) (d : ℝ) (m : ℕ) :
    extension w Y b i j d a m = 0 :=
  funext fun _ => by simp [extension,hi,hj]

theorem affine_pair (w : Witness) (Y : Config) (b : Block) (hij : i ≠ j)
    (n : V) (aux : I → I → ℂ) (d : ℝ) (k : I) :
    let v := feature w Y i j n aux d b
    (∑ a, affineAt b v a k) = affineAt b v i k + affineAt b v j k :=
  two_anchors hij (fun a => affineAt b (feature w Y i j n aux d b) a k)
    fun _ hi hj => by simp [affineAt,J,pairing,feature,inactive w Y b hi hj]

theorem cost_pair (w : Witness) (Y : Config) (b : Block) (hij : i ≠ j)
    (n : V) (aux : I → I → ℂ) (d : ℝ) :
    let v := feature w Y i j n aux d b
    (∑ a, normAt b v a) = normAt b v i + normAt b v j :=
  two_anchors hij (fun a => normAt b (feature w Y i j n aux d b) a)
    fun _ hi hj => by simp [normAt,pairing,feature,inactive w Y b hi hj]

end
end T17.Anchors.Local

