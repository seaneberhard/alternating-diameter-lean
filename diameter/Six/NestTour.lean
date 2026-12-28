import Six.NestPattern
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Basic

/-!
# The signed tour of a collision

Paper.tex lines 908–920. The first walk runs forwards and the second walks
backwards. The turns at the first and last unequal signs become double jumps.
All other letters are retained signed unit steps. Indices start at zero.
-/

namespace Six.NestTour

open Equiv Six.NestChain Six.NestPattern

variable {X : Type*} (A B : Perm X)

/-- Invert a signed word in chronological order. -/
def backwards (u : List Letter) := u.reverse.map flip

@[simp] theorem backwards_nil : backwards [] = [] := rfl

@[simp] theorem backwards_cons (a : Letter) (u : List Letter) :
    backwards (a :: u) = backwards u ++ [flip a] := by
  simp [backwards]

@[simp] theorem backwards_length (u : List Letter) : (backwards u).length = u.length := by
  simp [backwards]

theorem backwards_eval (u : List Letter) : eval A B (backwards u) = (eval A B u)⁻¹ := by
  induction u with
  | nil => simp [eval]
  | cons a u ih =>
    rw [backwards_cons, eval_append, ih]
    simp [eval, act_flip]

theorem backwards_alternates {c d : Bool} {u : List Letter}
    (hu : Alternates c u d) : Alternates (!d) (backwards u) (!c) := by
  induction u generalizing c with
  | nil =>
    change c = d at hu
    subst c
    rfl
  | cons a u ih =>
    rw [backwards_cons]
    apply (ih hu.2).append
    simp only [Bool.not_not]
    exact ⟨hu.1,rfl⟩

theorem backwards_retained {x : X} {u : List Letter}
    (hu : Retained A B u x) : Retained A B (backwards u) (eval A B u x) := by
  induction u generalizing x with
  | nil => trivial
  | cons a u ih =>
    rw [backwards_cons, retained_append, backwards_eval, eval, Perm.mul_apply]
    refine ⟨ih hu.2, ?_⟩
    have cancel (g : Perm X) (z : X) : g⁻¹ (g z) = z := g.symm_apply_apply z
    rw [cancel, Retained, act_flip, cancel]
    refine ⟨?_,trivial⟩
    intro e
    exact hu.1 ((act A B a).symm_apply_eq.mp e).symm

/-- The prefix before an interior centre has one less than a whole
number of spacings since the first double jump. -/
theorem centre_cut (i : ℕ) (c : Bool) (p v : List Bool) (s : Bool) :
    ∃ t, segment i c (p ++ s :: v) =
      segment i c p ++ (axis i (nextColour (!c) p.length),s) :: t := by
  refine ⟨after i (!c) p v ++ wing i (nextColour (!c) (p ++ s :: v).length) false, ?_⟩
  unfold segment before
  rw [walk_split]
  simp only [before, List.append_assoc, List.cons_append]

theorem segment_centre (i : ℕ) (c : Bool) (u : List Bool) (j : ℕ) (hj : j < u.length) :
    ∃ h : (j+1)*2^i - 1 < (segment i c u).length,
      (segment i c u)[(j+1)*2^i - 1]'h = (axis i (nextColour (!c) j),u[j]) := by
  obtain ⟨t,ht⟩ := centre_cut i c (u.take j) (u.drop (j+1)) u[j]
  rw [List.getElem_cons_drop, List.take_append_drop, List.length_take, min_eq_left hj.le] at ht
  have hp := segment_length i c (u.take j)
  rw [List.length_take, min_eq_left hj.le] at hp
  rw [ht, ← hp, Nat.add_sub_cancel]
  refine ⟨by simp,?_⟩
  simp


/-! The two special jumps are stored as single letters flagged as double. -/

abbrev Beat := Letter × Bool

def power (a : Beat) : ℤ :=
  if a.2 then (if a.1.2 then -2 else 2) else (if a.1.2 then -1 else 1)

def pack (u : List Letter) := u.map fun a => (a,false)

/-- The second arc must be traversed in reverse, with every sign changed. -/
def beads (a : Letter) (u : List Letter) (b : Letter) (v : List Letter) :=
  (a,true) :: (pack u ++ (b,true) :: pack (backwards v))

theorem beads_alternate {a b : Letter} {u v : List Letter}
    (hu : Alternates (!a.1) u b.1) (hv : Alternates (!a.1) v b.1) :
    Alternates a.1 ((beads a u b v).map Prod.fst) a.1 := by
  have hp (l : List Letter) : (pack l).map Prod.fst = l := by simp [pack, Function.comp_def]
  simp only [beads, List.map_cons, List.map_append, hp]
  have hb := backwards_alternates hv
  rw [Bool.not_not] at hb
  exact ⟨rfl, hu.append ⟨rfl,hb⟩⟩

def Good (a : Beat) (x y : X) : Prop :=
  let g := if a.1.1 then B else A
  (g ^ power a) x = y ∧ x ≠ y ∧ (power a = 1 ∨ power a = -1 → g (g x) ≠ x)

def Path : List Beat → X → X → Prop
  | [], x, y => x = y
  | a :: l, x, y => ∃ z, Good A B a x z ∧ Path l z y

theorem path_append {l r : List Beat} {x y z : X}
    (hl : Path A B l x y) (hr : Path A B r y z) : Path A B (l ++ r) x z := by
  induction l generalizing x with
  | nil =>
    change x = y at hl
    subst x
    exact hr
  | cons a l ih =>
    obtain ⟨t,ht,h⟩ := hl
    exact ⟨t,ht,ih h⟩

theorem good_unit (a : Letter) (x : X) (h : act A B a (act A B a x) ≠ x) :
    Good A B (a,false) x (act A B a x) := by
  have ne : x ≠ act A B a x := fun e => h (by rw [← e, ← e])
  refine ⟨?_,ne,fun _ => ?_⟩
  · rcases a with ⟨c,s⟩
    cases s <;> cases c <;> simp [power, act, signed]
  · rcases a with ⟨c,s⟩
    cases s
    · exact h
    · intro e
      apply h
      let g := if c then B else A
      change g.symm (g.symm x) = x
      rw [g.symm_apply_eq, g.symm_apply_eq]
      exact e.symm

theorem good_double (a : Letter) (x : X) (h : act A B a (act A B a x) ≠ x) :
    Good A B (a,true) x (act A B a (act A B a x)) := by
  refine ⟨?_,Ne.symm h,?_⟩
  · rcases a with ⟨c,s⟩
    cases s <;> cases c <;> simp [power, act, signed, sq, Perm.mul_apply]
  · simp [power]
    split <;> norm_num

theorem path_pack {u : List Letter} {x : X} (h : Retained A B u x) :
    Path A B (pack u) x (eval A B u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a l ih => exact ⟨_,good_unit A B a x h.1, ih h.2⟩

theorem path_circuit {a b : Letter} {u v : List Letter} {x : X}
    (h : CleanCircuit A B a u b v x) : Path A B (beads a u b v) x x := by
  obtain ⟨hc,ha,hu,hb,hv⟩ := h
  refine ⟨_,good_double A B _ _ ha, path_append A B (path_pack A B hu) ?_⟩
  refine ⟨_,good_double A B _ _ hb,?_⟩
  have e : act A B b (act A B b (across A B a u x)) = eval A B v x :=
    (eval A B v).symm_apply_eq.mp hc
  simp only [across, Perm.mul_apply] at e
  rw [e]
  have hv' := path_pack A B (backwards_retained A B hv)
  rw [backwards_eval] at hv'
  rw [show (eval A B v)⁻¹ (eval A B v x) = x from (eval A B v).symm_apply_apply x] at hv'
  exact hv'

/-- A global sequence of vertices including the terminal vertex. -/
theorem path_positions {l : List Beat} {x y : X} (h : Path A B l x y) :
    ∃ w : ℕ → X, w 0 = x ∧ w l.length = y ∧
       ∀ i, (hi : i < l.length) → Good A B l[i] (w i) (w (i+1)) := by
  induction l generalizing x with
  | nil => exact ⟨fun _ => x, rfl, h, by simp⟩
  | cons a l ih =>
    obtain ⟨t,ha,ht⟩ := h
    obtain ⟨w,h0,hend,hsteps⟩ := ih ht
    refine ⟨fun i => match i with | 0 => x | j+1 => w j, rfl, hend, ?_⟩
    rintro (_|i) hi
    · simpa only [List.getElem_cons_zero,h0] using ha
    · exact hsteps i (Nat.lt_of_succ_lt_succ hi)


variable {q : ℕ} [NeZero q]

private theorem wrap {T : Type*} (f : ℕ → T) (h : f q = f 0) (r : Fin q) :
    f (r+1 : Fin q).val = f (r.val+1) := by
  cases q with
  | zero => exact Fin.elim0 r
  | succ k =>
    rw [Fin.val_add_one]
    split
    · rename_i he
      subst r
      exact h.symm
    · rfl

private def atColour : List Beat → Bool → ℕ → Bool
  | [], d, _ => d
  | a :: _, _, 0 => a.1.1
  | _ :: l, d, j+1 => atColour l d j

private theorem atColour_start {c d : Bool} {l : List Beat}
    (ha : Alternates c (l.map Prod.fst) d) : atColour l d 0 = c := by
  cases l
  · exact (show c = d from ha).symm
  · exact ha.1

private theorem atColour_end (l : List Beat) (d : Bool) : atColour l d l.length = d := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

private theorem atColour_get (l : List Beat) (d : Bool) (i : ℕ) (hi : i < l.length) :
    atColour l d i = l[i].1.1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i
    · rfl
    · exact ih _ (Nat.lt_of_succ_lt_succ hi)

private theorem atColour_succ {c d : Bool} {l : List Beat}
    (ha : Alternates c (l.map Prod.fst) d) (i : ℕ) (hi : i < l.length) :
    atColour l d (i+1) = !atColour l d i := by
  induction l generalizing i c with
  | nil => simp at hi
  | cons a l ih =>
    cases i
    · exact (atColour_start (l := l) ha.2).trans (congrArg Bool.not ha.1.symm)
    · exact ih ha.2 _ (Nat.lt_of_succ_lt_succ hi)

def ofBeads {d : Bool} (l : List Beat) (hl : l.length = q)
    (ha : Alternates d (l.map Prod.fst) d) : Script q where
  colour r := (l[r.val]'(hl.symm ▸ r.isLt)).1.1
  jump r := power (l[r.val]'(hl.symm ▸ r.isLt))
  alternates r := by
    have h : atColour l d q = atColour l d 0 := by
      rw [← hl, atColour_end, atColour_start ha]
    rw [← atColour_get l d, ← atColour_get l d, wrap _ h]
    exact atColour_succ ha _ (hl.symm ▸ r.isLt)
  valid r := by
    simp only [power]
    split <;> split <;> simp

theorem follows_of_path {l : List Beat} {x : X} {d : Bool} (hl : l.length = q)
    (ha : Alternates d (l.map Prod.fst) d) (h : Path A B l x x) :
    ∃ w, w (0 : Fin q) = x ∧ Follows A B (ofBeads l hl ha) w := by
  obtain ⟨w,h0,hend,hstep⟩ := path_positions A B h
  rw [hl] at hend
  refine ⟨fun r => w r.val, h0, ?_⟩
  intro i
  dsimp only
  rw [wrap w (hend.trans h0.symm)]
  exact hstep i (hl.symm ▸ i.isLt)


/-- The first double jump is in the first differing block, of colour c.
Its actual letter has colour axis i c. The last one's colour is determined
by the number of blocks in the interior. -/
def tape (i : ℕ) (c s t : Bool) (u v : List Bool) :=
  beads (axis i c,s) (segment i c u)
    (axis i (nextColour (!c) u.length),t) (segment i c v)

theorem tape_length (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length) :
    (tape i c s t u v).length = 2 * ((u.length+1)*2^i) := by
  simp only [tape, beads, pack, List.length_cons, List.length_append, List.length_map,
    backwards_length]
  have hu := segment_length i c u
  have hv := segment_length i c v
  rw [← h] at hv
  omega

theorem tape_alternates (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length) :
    Alternates (axis i c) ((tape i c s t u v).map Prod.fst) (axis i c) := by
  have hv := segment_alternates i c v
  rw [← h] at hv
  exact beads_alternate (a := (axis i c,s)) (b := (axis i (nextColour (!c) u.length),t))
    (segment_alternates i c u) hv

def script (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) : Script q :=
  ofBeads (tape i c s t u v) ((tape_length i c s t u v h).trans hq.symm)
    (tape_alternates i c s t u v h)

theorem script_follows (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) {x : X}
    (hx : CleanCircuit A B (axis i c,s) (segment i c u)
      (axis i (nextColour (!c) u.length),t) (segment i c v) x) :
    ∃ w, w (0 : Fin q) = x ∧ Follows A B (script i c s t u v h hq) w :=
  follows_of_path A B _ _ (path_circuit A B hx)

theorem marked_follows (i : ℕ) (c : Bool) (p r : List Bool) (s t : Bool)
    (u v : List Bool) (h : u.length = v.length) (hq : q = 2 * ((u.length+1)*2^i)) :
    ∃ σ : Perm X, ∀ x, Meets A B (walk i c (p ++ s :: (u ++ t :: r)))
          (walk i c (p ++ (!s) :: (v ++ (!t) :: r))) x →
      ∃ w, w (0 : Fin q) = σ x ∧
        Follows A B (script i (nextColour c p.length) s t u v h hq) w := by
  let k := nextColour c p.length
  let a : Letter := (axis i k,s)
  let b : Letter := (axis i (nextColour (!k) u.length),t)
  refine ⟨shift A B (before i c p) a, fun x hx => ?_⟩
  rw [walk_marked, walk_marked] at hx
  have haf : after i (!k) v r = after i (!k) u r := by simp [after, h]
  change Meets A B (marked (before i c p) a (segment i k u) b (after i (!k) u r))
    (marked (before i c p) (flip a) (segment i k v)
      (axis i (nextColour (!k) v.length), !t) (after i (!k) v r)) x at hx
  rw [haf, ← h] at hx
  exact script_follows A B i k s t u v h hq (meets_cleanCircuit A B _ _ _ _ _ _ _ hx)


/-! The signed unit jump at an interior centre reads its original bit,
with a sign reversal on the return trip. -/

private theorem slot_left (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) (r : Fin q)
    (j : ℕ) (hj : j < (segment i c u).length) (hr : r.val = j+1) :
    (script i c s t u v h hq).jump r =
      if (segment i c u)[j].2 then (-1:ℤ) else 1 := by
  have e : ∀ n, (hn : n < (tape i c s t u v).length) → n = j+1 →
      (tape i c s t u v)[n] = ((segment i c u)[j],false) := by
    rintro _ hn rfl
    simp only [tape, beads, pack, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
  unfold script ofBeads
  dsimp only
  rw [e _ _ hr]
  rfl

private theorem slot_right (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) (r : Fin q)
    (j : ℕ) (hj : j < (segment i c v).length) (hr : r.val + (j+1) = q) :
    (script i c s t u v h hq).jump r =
      if (segment i c v)[j].2 then (1:ℤ) else -1 := by
  let k := (segment i c v).length - (j+1)
  have hu := segment_length i c u
  have hv := segment_length i c v
  rw [← h] at hv
  have he : r.val = ((pack (segment i c u)).length + (k+1)) + 1 := by
    simp only [pack,List.length_map,k]
    omega
  have e : ∀ n, (hn : n < (tape i c s t u v).length) →
      n = ((pack (segment i c u)).length + (k+1)) + 1 →
      (tape i c s t u v)[n] = (flip (segment i c v)[j],false) := by
    rintro _ hn rfl
    simp only [tape, beads, List.getElem_cons_succ]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ]
    simp only [pack,backwards,List.getElem_map,List.getElem_reverse]
    have hk : (segment i c v).length - 1 - k = j := by unfold k; omega
    simp only [hk]
  unfold script ofBeads
  dsimp only
  rw [e _ _ he]
  cases hsign : (segment i c v)[j].2 <;> simp [power,NestChain.flip,hsign]

theorem script_left (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) (r : Fin q) (j : ℕ) (hj : j < u.length)
    (hr : r.val = (j+1)*2^i) :
    (script i c s t u v h hq).jump r = if u[j] then (-1:ℤ) else 1 := by
  obtain ⟨hk,he⟩ := segment_centre i c u j hj
  have hp : 0 < (j+1)*2^i := by positivity
  rw [slot_left i c s t u v h hq r _ hk (by omega)]
  simp only [he]

theorem script_right (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) (r : Fin q) (j : ℕ) (hj : j < v.length)
    (hr : r.val = q - (j+1)*2^i) :
    (script i c s t u v h hq).jump r = if v[j] then (1:ℤ) else -1 := by
  obtain ⟨hk,he⟩ := segment_centre i c v j hj
  have hp : 0 < (j+1)*2^i := by positivity
  have hc := segment_length i c v
  rw [← h] at hc
  rw [slot_right i c s t u v h hq r _ hk (by omega)]
  simp only [he]

theorem script_unit (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) (r : Fin q)
    (h0 : r.val ≠ 0) (hh : r.val ≠ q/2) : (script i c s t u v h hq).unit r := by
  have hu := segment_length i c u
  have hv := segment_length i c v
  rw [← h] at hv
  unfold Script.unit
  by_cases hr : r.val < q/2
  · rw [slot_left i c s t u v h hq r (r.val-1) (by omega) (by omega)]
    split <;> simp
  · rw [slot_right i c s t u v h hq r (q-r.val-1) (by omega) (by omega)]
    split <;> simp


theorem script_first (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) :
    (script i c s t u v h hq).jump 0 = if s then (-2:ℤ) else 2 := by
  rfl

theorem script_half (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) (r : Fin q) (hr : r.val = q/2) :
    (script i c s t u v h hq).jump r = if t then (-2:ℤ) else 2 := by
  have hu := segment_length i c u
  have he : r.val = (pack (segment i c u)).length + 1 := by
    simp only [pack,List.length_map]
    omega
  have e : ∀ n, (hn : n < (tape i c s t u v).length) →
      n = (pack (segment i c u)).length + 1 →
      (tape i c s t u v)[n] = ((axis i (nextColour (!c) u.length),t),true) := by
    rintro _ hn rfl
    simp [tape,beads]
  unfold script ofBeads
  dsimp only
  rw [e _ _ he]
  rfl

theorem segment_cons (i : ℕ) (c s : Bool) (u : List Bool) :
    segment i c (s :: u) =
      segment i c [] ++ (axis i (!c),s) :: segment i (!c) u := by
  simp only [segment,before,walk,block_split,List.append_assoc,List.cons_append,
    List.length_cons,List.length_nil,nextColour,List.nil_append]

/-- At every other position the sign is prescribed by the two wing
expansions and so cannot vary with the random signs. -/
theorem segment_fixed (i : ℕ) (c : Bool) (u v : List Bool) (h : u.length = v.length)
    (j : ℕ) (hu : j < (segment i c u).length) (hv : j < (segment i c v).length)
    (hj : ¬ 2^i ∣ j+1) : (segment i c u)[j] = (segment i c v)[j] := by
  induction u generalizing c v j with
  | nil =>
    have he : v = [] := List.length_eq_zero_iff.mp h.symm
    subst v
    rfl
  | cons s u ih =>
    cases v with
    | nil => simp at h
    | cons t v =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have h0 : (segment i c []).length + 1 = 2^i := by simpa using segment_length i c []
      simp only [segment_cons] at hu hv ⊢
      by_cases shortSide : j < (segment i c []).length
      · rw [List.getElem_append_left shortSide, List.getElem_append_left shortSide]
      have hne : j ≠ (segment i c []).length := by
        intro e
        exact hj (by rw [e,h0])
      let k := j - (segment i c []).length - 1
      have he : j - (segment i c []).length = k+1 := by unfold k; omega
      rw [List.getElem_append_right (le_of_not_gt shortSide),
        List.getElem_append_right (le_of_not_gt shortSide)]
      simp only [he, List.getElem_cons_succ]
      apply ih _ _ h
      intro hk
      apply hj
      rw [show j+1 = 2^i + (k+1) from by omega]
      exact dvd_add dvd_rfl hk

theorem script_fixed (i : ℕ) (c s t : Bool) (u v : List Bool) (h : u.length = v.length)
    (hq : q = 2 * ((u.length+1)*2^i)) (u' v' : List Bool) (h' : u'.length = v'.length)
    (hq' : q = 2 * ((u'.length+1)*2^i)) (r : Fin q) (hr : ¬ 2^i ∣ r.val) :
    (script i c s t u v h hq).jump r = (script i c s t u' v' h' hq').jump r := by
  have same : u.length = u'.length := by
    have eq : (u.length+1)*2^i = (u'.length+1)*2^i := by omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (by positivity) eq)
  have hu := segment_length i c u
  have hv := segment_length i c v
  have hu' := segment_length i c u'
  have hv' := segment_length i c v'
  rw [← h] at hv
  rw [← h'] at hv'
  have hzero : r.val ≠ 0 := by rintro he; exact hr (he ▸ dvd_zero _)
  have hhalf : r.val ≠ q/2 := by
    intro he
    exact hr (by rw [show r.val = (u.length+1)*2^i by omega]; exact dvd_mul_left _ _)
  by_cases hl : r.val < q/2
  · have he := segment_fixed i c u u' same (r.val-1) (by omega) (by omega)
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ r.val)])
    rw [slot_left i c s t u v h hq r (r.val-1) (by omega) (by omega),
      slot_left i c s t u' v' h' hq' r (r.val-1) (by omega) (by omega), he]
  · have hd : ¬ 2^i ∣ q-r.val-1+1 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ q-r.val)]
      intro hd
      apply hr
      have hdiv : 2^i ∣ q := by rw [hq]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      rw [show r.val = q - (q-r.val) by omega]
      exact Nat.dvd_sub hdiv hd
    have he := segment_fixed i c v v' (by omega) (q-r.val-1) (by omega) (by omega) hd
    rw [slot_right i c s t u v h hq r (q-r.val-1) (by omega) (by omega),
      slot_right i c s t u' v' h' hq' r (q-r.val-1) (by omega) (by omega), he]


/-- Classify distinct words before drawing conjugators. In the first
case there is only one distinct sign and retained meetings are impossible.
Otherwise the script is common to every draw. Only the permutation of the
starting letters depends on the draw, and the same permutation serves all
starts, including ordered pairs. -/
theorem sign_plan (i : ℕ) (c : Bool) (ss ts : List Bool)
    (hl : ss.length = ts.length) (hne : ss ≠ ts) :
    (∃ p r s, ss = p ++ s :: r ∧ ts = p ++ (!s) :: r ∧
      ∀ (A B : Perm X) (x : X), ¬ Meets A B (walk i c ss) (walk i c ts) x) ∨
    ∃ (p r : List Bool) (s t : Bool) (u v : List Bool) (h : u.length = v.length),
      ss = p ++ s :: (u ++ t :: r) ∧ ts = p ++ (!s) :: (v ++ (!t) :: r) ∧
      ∃ (q : ℕ) (hq : q = 2 * ((u.length+1)*2^i)) (_ : NeZero q),
        q ≤ 2 * ss.length * 2^i ∧
        ∀ A B : Perm X, ∃ σ : Perm X, ∀ x,
          Meets A B (walk i c ss) (walk i c ts) x →
          ∃ w, w (0 : Fin q) = σ x ∧
            Follows A B (script i (nextColour c p.length) s t u v h hq) w := by
  obtain ⟨p,r,s,⟨hs,ht⟩ | ⟨u,v,t,hs,ht,h⟩⟩ := split_differences ss ts hl hne
  · refine Or.inl ⟨p,r,s,hs,ht,?_⟩
    subst ss ts
    exact fun A B x h => no_single_sign_collision A B i c p r s (!s) x
      (by cases s <;> decide) h.1 h.2.2
  refine Or.inr ⟨p,r,s,t,u,v,h,hs,ht,2*((u.length+1)*2^i),rfl,⟨by positivity⟩,?_,?_⟩
  · rw [hs, Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
    simp only [List.length_append, List.length_cons]
    omega
  · subst ss ts
    exact fun A B => marked_follows A B i c p r s t u v h rfl

/-- The first sign in the experiment is fixed. Hence the common prefix
has positive length for either class of unequal sign words. -/
theorem nonempty_prefix {p u v : List Bool} {s : Bool}
    (h : (p ++ s :: u).head? = (p ++ (!s) :: v).head?) : 0 < p.length := by
  cases p with
  | nil => cases s <;> simp at h
  | cons => simp

/-- For a specified tape, one-letter and ordered-pair start counts both
have the same upper bound by reindexing. -/
theorem marked_counts [Fintype X] (i : ℕ) (c : Bool) (p r : List Bool) (s t : Bool)
    (u v : List Bool) (h : u.length = v.length) (hq : q = 2 * ((u.length+1)*2^i)) :
    let S := starts (Meets A B (walk i c (p ++ s :: (u ++ t :: r)))
      (walk i c (p ++ (!s) :: (v ++ (!t) :: r))))
    let T := starts (fun x => ∃ w, w (0 : Fin q) = x ∧
      Follows A B (script i (nextColour c p.length) s t u v h hq) w)
    S.card ≤ T.card ∧ S.offDiag.card ≤ T.offDiag.card := by
  obtain ⟨σ,hσ⟩ := marked_follows A B i c p r s t u v h hq
  exact reindex_counts σ hσ

end Six.NestTour
