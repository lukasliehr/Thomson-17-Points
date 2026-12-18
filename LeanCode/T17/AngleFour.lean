import T17.AngleAzimuth
import T17.LabelsTriple
import T17.MapThree

/-! Section 7, connectivity among four common neighbours. A single endpoint
suffices. The other endpoint places all four rays in a facing semicircle.
On each side of the base there is room for one inner and one outer ray.
Rays on the same side are in contact, as are the two inner ones. -/
namespace T17.Angle.Four
open Real
open scoped RealInnerProductSpace
noncomputable section

def R (p : ℝ) := √(1-p^2)
theorem Rnn (p : ℝ) : 0 ≤ R p := Real.sqrt_nonneg _
theorem Rle (p : ℝ) : R p ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
variable {p q x y t L₀ S T : ℝ}

theorem radial (hp : p ∈ Set.Icc a b) : R p ^ 2 = 1-p^2 := Real.sq_sqrt (rad_pos hp).le

theorem expand (t : ℝ) (hp : p ∈ Set.Icc a b) (x : ℝ) :
    prodAt t p x = t*p + R t*R p*cos x := by
  rw [prodAt,Real.sqrt_mul' _ (rad_pos hp).le]
  rfl

structure Ray (t p x : ℝ) : Prop where
  ht : t ≤ 267/1000
  hp : p ∈ Set.Icc a b
  hq : prodAt t p x ∈ Set.Icc a b

theorem pos_p (hp : p ∈ Set.Icc a b) : 0 ≤ p :=
  (show 0 ≤ a by norm_num [a]).trans hp.1

theorem Ray.lb (g : Ray t p x) (ht : t ≤ T) (hr : R t ≤ S)
    (hL : 0 ≤ L₀) (h : T^2 + (S*L₀)^2 < a^2) : L₀ ≤ cos x :=
  le_of_not_gt fun bad =>
    have hg : a ≤ t*p + R t*R p*cos x := g.hq.1.trans_eq (expand t g.hp x)
    have h₁ : R t*R p*cos x ≤ S*R p*L₀ :=
      (mul_le_mul_of_nonneg_left bad.le (mul_nonneg (Rnn _) (Rnn _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (Rnn _)) hL)
    have h₂ : a ≤ T*p + S*R p*L₀ :=
      hg.trans (add_le_add (mul_le_mul_of_nonneg_right ht (pos_p g.hp)) h₁)
    have hc : (T*p + S*R p*L₀)^2 ≤ T^2 + (S*L₀)^2 := by
      linarith only [sq_nonneg (T*R p-S*L₀*p),
        congrArg (fun z => (T^2+(S*L₀)^2)*z) (radial g.hp)]
    h.not_ge ((pow_le_pow_left₀ (by norm_num [a]) h₂ 2).trans hc)

theorem Ray.low (g : Ray t p x) (ht : t ≤ 0.20) : 0.26 ≤ cos x :=
  g.lb ht (Rle t) (by norm_num) (by norm_num [a])

theorem Ray.universal (g : Ray t p x) : 0.20 ≤ cos x :=
  if h : t ≤ 0.26 then g.lb h (Rle t) (by norm_num) (by norm_num [a])
  else
    have hs : R t ≤ 0.966 := (Real.sqrt_le_left (by norm_num)).mpr (by
      linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h))
        (show 0 ≤ t+0.26 by linarith only [le_of_not_ge h])])
    g.lb g.ht hs (by norm_num) (by norm_num [a])

theorem Ray.base_R (g : Ray t p x) (ht : 0.20 ≤ t) : 0.96 ≤ R t :=
  Real.le_sqrt_of_sq_le (by
    linarith only [ht,g.ht,mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr g.ht)])

theorem Rfloor (hp : p ∈ Set.Icc a b) : 1.15-0.65*p ≤ R p :=
  Real.le_sqrt_of_sq_le (by
    linarith only [show 33/100 ≤ p from hp.1, show p ≤ 734/1000 from hp.2,
      show 0 ≤ (p-33/100)*(734/1000-p) from
        mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)])

theorem Ray.constrain (g : Ray t p x) (ht : 0.20 ≤ t)
    (hc : S ≤ cos x) (hs : 0 ≤ S) :
    0.20*p + 0.96*(1.15-0.65*p)*S ≤ 734/1000 :=
  have hf : 0 ≤ 1.15-0.65*p := by linarith only [show p ≤ 734/1000 from g.hp.2]
  have hm := mul_le_mul (g.base_R ht) (Rfloor g.hp) hf (Rnn t)
  (add_le_add (mul_le_mul_of_nonneg_right ht (pos_p g.hp))
    (mul_le_mul hm hc hs (mul_nonneg (Rnn _) (Rnn _)))).trans
      ((expand t g.hp x).ge.trans g.hq.2)

theorem Ray.high (g : Ray t p x) (ht : 0.20 ≤ t) : cos x ≤ 0.99 :=
  le_of_not_gt fun h =>
    by linarith only [g.constrain ht h.le (by norm_num), show p ≤ 734/1000 from g.hp.2]

theorem Ray.large (g : Ray t p x) (ht : 0.20 ≤ t) (hc : 0.78 ≤ cos x) : 0.40 ≤ p :=
  by linarith only [g.constrain ht hc (by norm_num)]

theorem dot_bound (hs : 0 ≤ sin x*sin y)
    (h : cos x ^ 2 + cos y ^ 2 + L₀^2 - 2*L₀*cos x*cos y ≤ 1) :
    L₀ ≤ cos (x-y) := by
  rw [Real.cos_sub, ← sub_le_iff_le_add']
  exact
    have e : (sin x*sin y)^2 = (1-cos x^2)*(1-cos y^2) := by rw [mul_pow,sin_sq,sin_sq]
    le_of_sq_le_sq (by linarith only [h,e]) hs

private theorem same_min_left (hk : 0 ≤ L₀) (hx : L₀ ≤ cos x) (hy : L₀ ≤ cos y)
    (h : sin x ^ 2 ≤ sin x*sin y) : L₀ ≤ cos (x-y) := by
  linarith only [h, Real.sin_sq_add_cos_sq x, Real.cos_sub x y,
    mul_nonneg (hk.trans hx) (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr (cos_le_one x))
      (sub_nonneg.mpr (le_trans hx (cos_le_one x))),
    mul_nonneg (hk.trans hx) (sub_nonneg.mpr (cos_le_one x))]

theorem same_min (hs : 0 ≤ sin x*sin y) (hk : 0 ≤ L₀)
    (hx : L₀ ≤ cos x) (hy : L₀ ≤ cos y) : L₀ ≤ cos (x-y) :=
  have aux {x y : ℝ} (hs : 0 ≤ sin x*sin y) (h : sin x ^ 2 ≤ sin y ^ 2) :
      sin x ^ 2 ≤ sin x*sin y :=
    le_of_sq_le_sq (by simpa only [sq (sin x ^ 2), mul_pow] using
      (mul_le_mul_of_nonneg_left h (sq_nonneg (sin x)))) hs
  (le_total (sin x ^ 2) (sin y ^ 2)).elim
    (fun h => same_min_left hk hx hy (aux hs h))
    (fun h => (same_min_left hk hy hx (aux (hs.trans_eq (mul_comm _ _)) h)).trans_eq
      ((congrArg cos (neg_sub x y)).symm.trans (cos_neg _)))

theorem dot20 (hs : 0 ≤ sin x*sin y)
    (hx : 0.20 ≤ cos x) (hy : 0.20 ≤ cos y)
    (ux : cos x ≤ 0.78) (uy : cos y ≤ 0.78) :
    0.768 ≤ cos (x-y) :=
  dot_bound hs (by
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ux),
      mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr uy),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr uy)])

theorem dot26 (hs : 0 ≤ sin x*sin y)
    (hx : 0.26 ≤ cos x) (hy : 0.26 ≤ cos y)
    (ux : cos x ≤ 0.80) (uy : cos y ≤ 0.80) :
    0.768 ≤ cos (x-y) :=
  dot_bound hs (by
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ux),
      mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr uy),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr uy)])

theorem wide (hs : 0 ≤ sin x*sin y)
    (hx : 0.20 ≤ cos x) (hy : 0.20 ≤ cos y)
    (ux : cos x ≤ 0.26) (uy : cos y ≤ 0.99) :
    0.26 ≤ cos (x-y) :=
  dot_bound hs (by
    linarith only [hx,uy,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr ux),
      mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr uy),
      mul_nonneg (sub_nonneg.mpr ux) (sub_nonneg.mpr uy)])

theorem contact26 (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (h : 0.26 ≤ cos x) : a ≤ prodAt p q x :=
  le_of_not_gt fun hh =>
    have hd : √(D a) < 0.26 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [D,a])
    hd.not_ge (h.trans (nonedge_cos a_mem hp hq hp.1 hh.le))

theorem radial40 (hp : p ∈ Set.Icc a b) (hx : 0.40 ≤ p) : 1.5*(1-p) ≤ R p :=
  Real.le_sqrt_of_sq_le (by
    linarith only [hx,show p ≤ 734/1000 from hp.2, mul_nonneg (sub_nonneg.mpr hx)
      (show 0 ≤ 1-p by linarith only [show p ≤ 734/1000 from hp.2])])

theorem ray_product40 (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b)
    (hx : 0.40 ≤ p) (hy : 0.40 ≤ q) (h : 0.21 ≤ cos x) : a ≤ prodAt p q x :=
  have hr := mul_le_mul (radial40 hp hx) (radial40 hq hy)
    (by linarith only [show q ≤ 734/1000 from hq.2]) (Rnn _)
  have h₁ := mul_le_mul hr h (by norm_num) (mul_nonneg (Rnn _) (Rnn _))
  have h₂ : 33/100 ≤ p*q + R p*R q*cos x := by
    linarith only [hx,hy,h₁,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  h₂.trans_eq (expand p hq x).symm

theorem center_dot {k : ℝ} (hk : 0 ≤ k) (hx : k ≤ cos x) (hy : k ≤ cos y) :
    2*k^2 - 1 ≤ cos (x-y) := by
  linarith only [pow_le_pow_left₀ hk hx 2, pow_le_pow_left₀ hk hy 2,
    mul_le_mul hx hy hk (hk.trans hx), sq_nonneg (sin x + sin y), sin_sq_add_cos_sq x,
    sin_sq_add_cos_sq y, Real.cos_sub x y]

def threshold (t : ℝ) : ℝ := if t ≤ 0.20 then 0.80 else 0.78

theorem threshold_min (t : ℝ) : 0.78 ≤ threshold t :=
  if h : t ≤ 0.20 then (show (0.78:ℝ) ≤ 0.80 by norm_num).trans_eq
      (show threshold t = 0.80 from if_pos h).symm
    else (show threshold t = 0.78 from if_neg h).ge

theorem center_contact (hx : Ray t p x) (hy : Ray t q y)
    (cx : threshold t ≤ cos x) (cy : threshold t ≤ cos y) :
    a ≤ prodAt p q (x-y) :=
  have h := center_dot (by linarith only [threshold_min t]) cx cy
  if ht : t ≤ 0.20 then
    have e : threshold t = 0.80 := if_pos ht
    contact26 hx.hp hy.hp (by linarith only [h,congrArg (fun v => v^2) e])
  else
    have e : threshold t = 0.78 := if_neg ht
    have l := (le_of_not_ge ht : 0.20 ≤ t)
    ray_product40 hx.hp hy.hp (hx.large l (e.ge.trans cx))
      (hy.large l (e.ge.trans cy)) (by linarith only [h,congrArg (fun v => v^2) e])


theorem along (hx : Ray t p x) (hy : Ray t q y)
    (hs : 0 ≤ sin x*sin y) : a ≤ prodAt p q (x-y) :=
  contact26 hx.hp hy.hp <|
    if ht : t ≤ 0.20 then same_min hs (by norm_num) (hx.low ht) (hy.low ht)
    else
      have h := (le_of_not_ge ht : 0.20 ≤ t)
      if h₁ : cos x ≤ 0.26 then wide hs hx.universal hy.universal h₁ (hy.high h)
      else if h₂ : cos y ≤ 0.26 then
        (wide (hs.trans_eq (mul_comm _ _)) hy.universal hx.universal h₂ (hx.high h)).trans_eq
          ((congrArg cos (neg_sub x y)).symm.trans (cos_neg _))
      else same_min hs (by norm_num) (le_of_not_ge h₁) (le_of_not_ge h₂)

def side (x : ℝ) : Bool := decide (0 ≤ sin x)
def center (t x : ℝ) : Bool := decide (threshold t ≤ cos x)
def color (t x : ℝ) : Bool × Bool := (side x,center t x)

theorem side_same (h : side x = side y) : 0 ≤ sin x * sin y :=
  have he : 0 ≤ sin x ↔ 0 ≤ sin y := by
    simpa only [side,decide_eq_true_eq] using (Iff.of_eq (congrArg (fun s => s = true) h))
  if hm : 0 ≤ sin x then mul_nonneg hm (he.mp hm)
  else mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hm) (le_of_not_ge (mt he.mpr hm))

theorem center_iff (t x : ℝ) : center t x = true ↔ threshold t ≤ cos x :=
  by simp only [center,decide_eq_true_eq]

theorem separate (hx : Ray t p x) (hy : Ray t q y) (hcap : prodAt p q (x-y) ≤ b)
    (h : color t x = color t y) : False :=
  have hs := side_same (show side x = side y from congrArg Prod.fst h)
  have he : threshold t ≤ cos x ↔ threshold t ≤ cos y :=
    (center_iff t x).symm.trans ((Iff.of_eq (congrArg (fun p => p.2 = true) h)).trans
      (center_iff t y))
  have dot : 0.768 ≤ cos (x-y) :=
    if hc : threshold t ≤ cos x then
      (show (0.768:Real) ≤ 0.78 by norm_num).trans ((threshold_min t).trans
        (same_min hs (by linarith only [threshold_min t]) hc (he.mp hc)))
    else
      have h₁ := le_of_not_ge hc
      have h₂ := le_of_not_ge (mt he.mpr hc)
      if ht : t ≤ 0.20 then
        dot26 hs (hx.low ht) (hy.low ht) (h₁.trans_eq (if_pos ht)) (h₂.trans_eq (if_pos ht))
      else dot20 hs hx.universal hy.universal (h₁.trans_eq (if_neg ht)) (h₂.trans_eq (if_neg ht))
  have hL : √L < 0.768 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [L,a,b])
  hL.not_ge (dot.trans (cos_le_of_product hx.hp hy.hp hcap))

/- Four available colors are the two sides of the base times the
inner/outer distinction. Two occupied positions cannot have the same color. -/
open T17.Drawing T17.Counts
variable {Y : Config} {s : Finset Label} {u v : Label}

def GlobalCap (Y : Config) := ∀ i j, i ≠ j → gram Y i j ≤ 0.734

theorem gram_le (hc : GlobalCap Y) {i j : Label} (hn : i ≠ j) : gram Y i j ≤ b :=
  (hc i j hn).trans (by norm_num [b])

theorem neighbor (hc : GlobalCap Y) {i j : Label} (h : Adj Y i j) :
    gram Y i j ∈ Set.Icc a b :=
  ⟨(show a ≤ 0.33 by norm_num [a]).trans (mem_neighbors.mp h).2,
   gram_le hc (mem_neighbors.mp h).1.symm⟩

theorem base_cap (ha : admissible Y) (hc : GlobalCap Y) (hne : u ≠ v)
    (hn : ¬ Adj Y u v) (hs : s.card = 4) (hw : ∀ i ∈ s, Adj Y u i ∧ Adj Y v i) :
    gram Y u v ≤ 267/1000 :=
  le_of_not_gt fun bad =>
    have ht : gram Y u v ≤ a := le_of_not_ge fun hh =>
      hn (mem_neighbors.mpr ⟨hne.symm, (show 0.33 ≤ a by norm_num [a]).trans hh⟩)
    let vol (k : Label) := Labels.Many.volume (Y u) (Y v) (Y k)
    have hvol : ∀ i ∈ s.toList, ∀ j ∈ s.toList, i ≠ j → vol i * vol j < 0 :=
      fun _ hi _ hj he =>
        let h₁ := hw _ (Finset.mem_toList.mp hi)
        let h₂ := hw _ (Finset.mem_toList.mp hj)
        Labels.Many.volume_negative (ha.2 _) (ha.2 _) (ha.2 _) (ha.2 _)
          ⟨bad.le,ht⟩ (neighbor hc h₁.1) (neighbor hc h₁.2) (neighbor hc h₂.1)
          (neighbor hc h₂.2) (gram_le hc he)
    let ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ :=
      Labels.Many.three_of_length s.nodup_toList (by simp [hs])
    Labels.Many.no_triple (hvol i hi j hj hij) (hvol i hi k hk hik) (hvol j hj k hk hjk)

abbrev Walk (Y : Config) (s : Finset Label) :=
  Relation.ReflTransGen (fun i j => i ∈ s ∧ j ∈ s ∧ Adj Y i j)

theorem single {i j : Label} (hi : i ∈ s) (hj : j ∈ s) (hg : a ≤ gram Y i j) :
    Walk Y s i j :=
  if he : i = j then he ▸ Relation.ReflTransGen.refl
  else Relation.ReflTransGen.single
    ⟨hi,hj,mem_neighbors.mpr ⟨Ne.symm he,(show 0.33 ≤ a by norm_num [a]).trans hg⟩⟩

theorem connect (hc : GlobalCap Y) (hs : s.card = 4)
    (f : Label → ℝ) (hr : ∀ i ∈ s, Ray t (gram Y u i) (f i))
    (hprod : ∀ i j, gram Y i j = prodAt (gram Y u i) (gram Y u j) (f i - f j)) :
    ∀ i ∈ s, ∀ j ∈ s, Walk Y s i j :=
  let code (i : Label) := color t (f i)
  have hi : Set.InjOn code ↑s :=
    fun i hi j hj he => Classical.byContradiction fun hn =>
      separate (hr i hi) (hr j hj) ((hprod i j).ge.trans (gram_le hc hn)) he
  have hsurj : Set.SurjOn code ↑s ↑(Finset.univ : Finset (Bool × Bool)) :=
    Finset.surjOn_of_injOn_of_card_le code (fun _ _ => Finset.mem_univ _) hi
      ((show (Finset.univ : Finset (Bool × Bool)).card ≤ 4 by decide).trans hs.ge)
  have hub (i : Label) : ∃ k ∈ s, side (f k) = side (f i) ∧ threshold t ≤ cos (f k) :=
    have hu : (side (f i),true) ∈ (Finset.univ : Finset (Bool × Bool)) := Finset.mem_univ _
    let ⟨k,hk,he⟩ := hsurj hu
    ⟨k,hk,congrArg Prod.fst he,(center_iff t (f k)).mp (congrArg Prod.snd he)⟩
  fun i hi j hj =>
    let ⟨k,hk,sk,ck⟩ := hub i
    let ⟨l,hl,sl,cl⟩ := hub j
    have edge {x y : Label} (hx : x ∈ s) (hy : y ∈ s)
        (h : a ≤ prodAt (gram Y u x) (gram Y u y) (f x - f y)) :
        Walk Y s x y := single hx hy (h.trans_eq (hprod x y).symm)
    (edge hi hk (along (hr _ hi) (hr _ hk) (side_same sk.symm))).trans
      ((edge hk hl (center_contact (hr _ hk) (hr _ hl) ck cl)).trans
        (edge hl hj (along (hr _ hl) (hr _ hj) (side_same sl))))

theorem facing (ha : admissible Y) (hc : GlobalCap Y) (hne : u ≠ v)
    (hn : ¬ Adj Y u v) (hs : s.card = 4) (hw : ∀ i ∈ s, Adj Y u i ∧ Adj Y v i) :
    ∀ i ∈ s, ∀ j ∈ s, Walk Y s i j :=
  let ⟨ψ,hψ⟩ := Azimuth.coordinates (ha.2 u)
  let f (i : Label) := ψ (Y i)-ψ (Y v)
  have hprod (i j : Label) :
      gram Y i j = prodAt (gram Y u i) (gram Y u j) (f i - f j) :=
    (hψ (Y i) (Y j) (ha.2 i) (ha.2 j)).trans
      (congrArg (prodAt _ _) (sub_sub_sub_cancel_right _ _ _).symm)
  have ht := base_cap ha hc hne hn hs hw
  have hr : ∀ i ∈ s, Ray (gram Y u v) (gram Y u i) (f i) :=
    fun i hi =>
      have e : prodAt (gram Y u v) (gram Y u i) (f i) = gram Y v i :=
        (Azimuth.prod_at_cos _ _ ((congrArg cos (neg_sub (ψ (Y v)) (ψ (Y i)))).symm.trans
          (cos_neg _))).trans (hψ _ _ (ha.2 v) (ha.2 i)).symm
      ⟨ht,neighbor hc (hw i hi).1, e.symm ▸ neighbor hc (hw i hi).2⟩
  connect hc hs f hr hprod

end
end T17.Angle.Four

namespace T17.Drawing

/-- Section 7. No embedding assumption is needed. -/
theorem four_connected {Y : Config} (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.734) : FourConnected Y :=
  fun _ _ hne hn _ hs hw => Angle.Four.facing ha hc hne hn hs hw

end T17.Drawing

#print axioms T17.Drawing.four_connected
