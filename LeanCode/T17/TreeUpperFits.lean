import T17.TreeUpperDomain

/-! Transfer A11 and the marked band bounds to each checked C15 root. -/
namespace T17.Upper
open T17.Labels T17.V34Batch T17.Packed
noncomputable section

variable {Y : Config} {s : ℕ} {m : ℝ} {v : Bool} {i j : Vertex}

def loZ : Fin 3 → ℤ := ![650,675,700]
def hiZ : Fin 3 → ℤ := ![675,700,734]

def low (v : Bool) (s : ℕ) (k : Fin 3) (i j : Vertex) : ℤ :=
  if joins (representative v) i j then loZ k
  else if augmented s i j then 330 else -1000

def high (s : ℕ) (k : Fin 3) (i j : Vertex) : ℤ :=
  if augmented s i j then (if edge diagonals i j then hiZ k else 734)
  else if (Links.common s i j).length = 0 then -230
  else if (Links.common s i j).length = 1 then 250
  else if (Links.common s i j).length = 2 then 330 else 267

def fits (v : Bool) (s : ℕ) (k : Fin 3) (i j : Vertex) (I : Interval) : Prop :=
  let W := (Links.common s i j).toFinset
  i ≠ j ∧ 0 < I.m ∧ 0 < I.n ∧ high s k i j * I.n ≤ I.h * 1000 ∧
    (I.l * 1000 ≤ low v s k i j * I.m ∨
      (0 < W.card ∧ (I.l + I.m) * Pilot.den s W * 20 ≤ (W.card : ℤ)^2 * 4356 * I.m))

instance (v : Bool) (s : ℕ) (k : Fin 3) (i j : Vertex) (I : Interval) :
    Decidable (fits v s k i j I) := by unfold fits; infer_instance

def Ticket.pattern (t : Ticket) := (patterns t.vertical)[t.idx]?.getD 0

def Ticket.correct (t : Ticket) := decide (∀ p : Trees.Pair,
  fits t.vertical t.pattern t.band (unpair p).1 (unpair p).2 (interval (t.cell p)))

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
theorem fits_tickets : tickets.all Ticket.correct = true := by decide +kernel

theorem low_bound {k : Fin 3} (ha : admissible Y) (h : hasMark Y v s m)
    (hl : (loZ k:ℝ)/1000 ≤ m) : (low v s k i j : ℝ) / 1000 ≤ ip Y i j :=
  if h₁ : joins (representative v) i j = true then
    by simpa only [low, h₁, if_true] using
      hl.trans_eq (h.2.1.symm.trans (value_of_joins Y h₁))
  else if h₂ : augmented s i j = true then
    by simpa [low, h₁, h₂] using (show (330:ℝ)/1000 ≤ ip Y i j by
      linarith only [contact_floor h.1 h₂])
  else by
    simpa [low, h₁, h₂, ip] using neg_one_le_real_inner_of_norm_eq_one
      (ha.2 (order.symm i)) (ha.2 (order.symm j))

theorem high_bound {k : Fin 3} (hc : capped Y) (he : Pilot.Upper Y s) (hne : i ≠ j)
    (h : hasMark Y v s m) (hu : m ≤ (hiZ k:ℝ)/1000) :
    ip Y i j ≤ (high s k i j : ℝ) / 1000 := by
  unfold high
  split_ifs with h₁ h₂ h₃ h₄ h₅
  · exact (h.2.2 i j h₂).trans hu
  · exact (hc i j hne).trans (by norm_num)
  · exact (he.zero i j hne (Bool.eq_false_iff.mpr h₁) h₃).trans (by norm_num)
  · exact (he.one i j hne (Bool.eq_false_iff.mpr h₁) h₄).trans (by norm_num)
  · exact (noncontact_ceiling h.1 hne (Bool.eq_false_iff.mpr h₁)).le.trans (by norm_num)
  · exact (he.many i j hne (Bool.eq_false_iff.mpr h₁) (by omega)).trans (by norm_num)

theorem fits_mem {k : Fin 3} (ha : admissible Y) (hc : capped Y) (he : Pilot.Upper Y s)
    (h : hasMark Y v s m) (hl : (loZ k:ℝ)/1000 ≤ m) (hu : m ≤ (hiZ k:ℝ)/1000)
    {I : Interval} (hf : fits v s k i j I) : I.Mem (ip Y i j) :=
  let ⟨hne, hm, hn, hh, hlo⟩ := hf
  let hm' : (0:ℝ) < I.m := Int.cast_pos.mpr hm
  let hn' : (0:ℝ) < I.n := Int.cast_pos.mpr hn
  ⟨hlo.elim
    (fun hl' => le_trans
      ((div_le_div_iff₀ hm' (by norm_num : (0:ℝ)<1000)).mpr (by exact_mod_cast hl'))
      (low_bound ha h hl))
    (fun hx => Pilot.cs_ok ha h.1 hc hm (Links.common s i j).toFinset
      (fun _ hk => List.mem_toFinset.mp hk) hx.1 hx.2),
   (high_bound hc he hne h hu).trans
     ((div_le_div_iff₀ (by norm_num : (0:ℝ)<1000) hn').mpr (by exact_mod_cast hh))⟩

theorem exclude_marked {t : Ticket} (ht : t ∈ tickets)
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (hi : (patterns t.vertical)[t.idx]? = some s) (h : hasMark Y t.vertical s m)
    (hlo : (loZ t.band:ℝ)/1000 ≤ m) (hhi : m ≤ (hiZ t.band:ℝ)/1000) : False :=
  let hs : t.pattern = s := by simp [Ticket.pattern, hi]
  let ok : ∀ p : Trees.Pair, fits t.vertical t.pattern t.band
      (unpair p).1 (unpair p).2 (interval (t.cell p)) :=
    of_decide_eq_true (List.all_eq_true.mp fits_tickets t ht)
  let hd : domain t (Y ∘ order.symm) := fun p =>
    fits_mem ha hc he h hlo hhi (hs ▸ ok p)
  (exclude ht (admissible_congruent (Pilot.reorder Y) ha) hd).not_ge
    ((energy_congruent (Pilot.reorder Y)).le.trans hu)


def idOf : Band → Fin 3
  | .first => 0
  | .middle => 1
  | .last => 2

theorem lower_id (b : Band) : (loZ (idOf b):ℝ)/1000 = b.lo := by
  cases b <;> norm_num [idOf, Band.lo, loZ]
  exact (show ((700:ℤ):ℝ) / 1000 = 7 / 10 by norm_num)

theorem upper_id (b : Band) : (hiZ (idOf b):ℝ)/1000 = b.hi := by
  cases b <;> norm_num [idOf, Band.hi, hiZ]
  exact (show ((734:ℤ):ℝ) / 1000 = 367 / 500 by norm_num)

def complete : List Job := [(true,18),(true,29),(true,34),(true,35),(false,26),(false,31)]

def ticketFor (p : Job) (k : Fin 3) (t : Ticket) : Bool :=
  (t.vertical == p.1) && (t.idx == p.2) && (t.band == k)

set_option maxHeartbeats 4000000 in
theorem covered : ∀ p ∈ complete, ∀ k, tickets.any (ticketFor p k) = true := by
  decide +kernel

/-- C15, all three closed upper bands for each of the six listed jobs. -/
theorem upper_direct {p : Job} (hp : p ∈ complete) (b : Band)
    (ha : admissible Y) (hu : energy Y ≤ U) (hc : capped Y) (he : Pilot.Upper Y s)
    (hi : (patterns p.1)[p.2]? = some s) (h : hasMark Y p.1 s m)
    (hlo : b.lo ≤ m) (hhi : m ≤ b.hi) : False :=
  let ⟨t, ht, hmask⟩ := List.any_eq_true.mp (covered p hp (idOf b))
  let code : (t.vertical = p.1 ∧ t.idx = p.2) ∧ t.band = idOf b :=
    by simpa only [ticketFor, Bool.and_eq_true, beq_iff_eq] using hmask
  exclude_marked ht ha hu hc he (by simpa only [code.1.1,code.1.2] using hi)
    (by simpa only [code.1.1] using h)
    (by simpa only [code.2, lower_id] using hlo)
    (by simpa only [code.2, upper_id] using hhi)

end
end T17.Upper
