import Six.OrbitContinuation
import Six.OrbitFreshPath
import Six.OrbitUniform

/-!
# Labelled continuation paths and their exposure

Paper.tex lines 966–977. The index of the first free vertex is D. The
unrolled walk starts with the inverse block, and the continuation uses
only vertices outside the path defining the new fixed letter.
-/

noncomputable section
open Equiv Finset Babai.Alt Vtlean.NonVN Classical

namespace Six.OrbitTail

open OrbitFreshPath OrbitContinuation OrbitExpose NestChain NestKernel NestSigned NestPass

variable {n j T : ℕ} {α : Type*} {A₀ B₀ : Perm α} {w : List Letter}

abbrev Vertices (α : Type*) (w : List Letter) := Fin (w.length+1) ↪ α

/-- The initial portion of the walk and the continuation together form a
simple path. Spacing is imposed on edges following the central step. -/
structure Trace (A₀ B₀ : Perm α) (d : ℕ) (w : List Letter) (P : Vertices α w) : Prop where
  step : ∀ i : Fin w.length, act A₀ B₀ (w.get i) (P i.castSucc) = P i.succ
  short : ∀ i : Fin w.length,
    act A₀ B₀ (w.get i) (act A₀ B₀ (w.get i) (P i.castSucc)) ≠ P i.castSucc
  spaced : ∀ i j : Fin w.length, d ≤ i.val → d ≤ j.val → i ≠ j →
    (w.get i).1 = (w.get j).1 → ∀ x, End P i x → ∀ y, End P j y →
    ∀ s : Bool, act A₀ B₀ ((w.get i).1,s) x ≠ y

variable {d : ℕ} {P Q : Vertices α w}

theorem Trace.prefix_eval (hp : Trace A₀ B₀ d w P) (i : Fin (w.length+1)) :
    eval A₀ B₀ (w.take i.val) (P 0) = P i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [Fin.val_succ, List.take_succ_eq_append_getElem i.isLt, eval_append, Perm.mul_apply]
    rw [show eval A₀ B₀ (w.take i.val) (P 0) = P i.castSucc from ih]
    simpa only [eval, one_mul, List.get_eq_getElem] using hp.step i

theorem Trace.unique (hp : Trace A₀ B₀ d w P) (hq : Trace A₀ B₀ d w Q)
    (he : P 0 = Q 0) : P = Q := by
  apply Function.Embedding.ext
  intro i
  rw [← hp.prefix_eval i, ← hq.prefix_eval i, he]

theorem Trace.last_eval (hp : Trace A₀ B₀ d w P) :
    eval A₀ B₀ w (P 0) = P (Fin.last w.length) := by
  simpa using hp.prefix_eval (Fin.last w.length)

private theorem retained_of_short (A₀ B₀ : Perm α) (w : List Letter) (x : α)
    (h : ∀ i : Fin w.length, let z := eval A₀ B₀ (w.take i.val) x
      act A₀ B₀ (w.get i) (act A₀ B₀ (w.get i) z) ≠ z) : Retained A₀ B₀ w x := by
  induction w generalizing x with
  | nil => trivial
  | cons a w ih =>
    refine ⟨h ⟨0, by simp⟩, ih _ ?_⟩
    intro i
    exact h i.succ

theorem Trace.retained (hp : Trace A₀ B₀ d w P) : Retained A₀ B₀ w (P 0) := by
  apply retained_of_short
  intro i
  dsimp only
  rw [show eval A₀ B₀ (w.take i.val) (P 0) = P i.castSucc from hp.prefix_eval i.castSucc]
  exact hp.short i

def first (h : Perm (Fin n)) (g : Pair n) := g.1⁻¹ * h * g.1
def second (h : Perm (Fin n)) (g : Pair n) := g.2⁻¹ * h * g.2

abbrev Word (j : ℕ) (a : Signs (steps n)) := expanded j a

/-- The first block takes the opposite central edge. From that point
onward no vertex can be on the old candidate path. -/
def keepRaw (h : Perm (Fin n)) (g : Pair n) (j : ℕ) (x : Fin n) (a : Signs (steps n)) : Prop :=
  ∃ P : Vertices (Fin n) (Word j a), P 0 = x ∧ Trace (first h g) (second h g) (2^j) (Word j a) P ∧
    ∀ i, 2^j ≤ i.val → P i ∉ usedRaw h g j x

def keep (h : Perm (Fin n)) : Keep n :=
  fun g j x a => keepRaw h (g.1.val, g.2.val) j x a

theorem retained (h : Perm (Fin n)) (g : Draw n) (j : ℕ) (x : Fin n)
    (a : Signs (steps n)) (ha : keep h g j x a) :
    Retained (conj h left g) (conj h right g) (expanded j a) x := by
  obtain ⟨P, rfl, ht, _⟩ := ha
  exact ht.retained

def endRaw (h : Perm (Fin n)) (g : Pair n) (j : ℕ) (x : Fin n) (a : Signs (steps n)) :=
  eval (first h g) (second h g) (Word j a) x

def pairEvent (h : Perm (Fin n)) (j : ℕ) (x : Fin n) (a b : Signs (steps n)) (g : Pair n) :=
  goodRaw h g j x ∧ keepRaw h g j x a ∧ keepRaw h g j x b ∧ endRaw h g j x a = endRaw h g j x b

section Coordinates

variable {h : Perm (Fin n)} {g g' : Pair n} {x y : Fin n}
  {S : Finset (Fin n)}

def Agree (g g' : Pair n) (S : Finset (Fin n)) : Prop :=
  ∀ z ∈ S, g.1 z = g'.1 z ∧ g.2 z = g'.2 z

private theorem shift_eq (h u : Perm (Fin n)) (s : Bool) (x y : Fin n) :
    signed (u⁻¹ * h * u) s x = y ↔ signed h s (u x) = u y := by
  cases s
  · exact u.symm_apply_eq
  · change (u⁻¹ * h * u)⁻¹ x = y ↔ h⁻¹ (u x) = u y
    rw [show (u⁻¹ * h * u)⁻¹ x = y ↔ x = (u⁻¹ * h * u) y from
      (u⁻¹ * h * u).symm_apply_eq, show h⁻¹ (u x) = u y ↔ u x = h (u y) from
      h.symm_apply_eq]
    exact ⟨fun a => (u.symm_apply_eq.mp a.symm).symm,
      fun a => (u.symm_apply_eq.mpr a.symm).symm⟩

theorem Agree.edge (eq : Agree g g' S) (h : Perm (Fin n)) (a : Letter)
    (hx : x ∈ S) (hy : y ∈ S) :
    act (first h g) (second h g) a x = y ↔ act (first h g') (second h g') a x = y := by
  rcases a with ⟨c,s⟩
  cases c
  · change signed (g.1⁻¹ * h * g.1) s x = y ↔ signed (g'.1⁻¹ * h * g'.1) s x = y
    rw [shift_eq, shift_eq, (eq x hx).1, (eq y hy).1]
  · change signed (g.2⁻¹ * h * g.2) s x = y ↔ signed (g'.2⁻¹ * h * g'.2) s x = y
    rw [shift_eq, shift_eq, (eq x hx).2, (eq y hy).2]

theorem Agree.trace (eq : Agree g g' S) {P : Vertices (Fin n) w}
    (incl : ∀ i, P i ∈ S) (hp : Trace (first h g) (second h g) d w P) :
    Trace (first h g') (second h g') d w P := by
  have hstep (i : Fin w.length) := (eq.edge h (w.get i) (incl i.castSucc)
    (incl i.succ)).mp (hp.step i)
  refine ⟨hstep, ?_, ?_⟩
  · intro i
    rw [hstep]
    have heat := hp.short i
    rw [hp.step] at heat
    exact mt (eq.edge h (w.get i) (incl i.succ) (incl i.castSucc)).mpr heat
  · intro i j hi hj ne hc x hx y hy s
    have hx' : x ∈ S := by rcases hx with rfl | rfl <;> exact incl _
    have hy' : y ∈ S := by rcases hy with rfl | rfl <;> exact incl _
    exact mt (eq.edge h _ hx' hy').mpr (hp.spaced i j hi hj ne hc x hx y hy s)

theorem Agree.path (eq : Agree g g' S) {P : Vertices (Fin n) w}
    (incl : ∀ i, P i ∈ S) (hp : Path (first h g) (second h g) w P) :
    Path (first h g') (second h g') w P := by
  have ht : Trace (first h g) (second h g) 0 w P :=
    ⟨hp.step, hp.short, fun i j _ _ => hp.spaced i j⟩
  have ht' := eq.trace incl ht
  exact ⟨(eq.edge h (false, false) (incl 0) (incl 0)).mp hp.start,
    (eq.edge h (false, false) (incl _) (incl _)).mp hp.finish,
    ht'.step, ht'.short, fun i j => ht'.spaced i j (Nat.zero_le _) (Nat.zero_le _)⟩

theorem exposed_on {E : Pair n → Prop} (hS : S.card ≤ T)
    (stable : ∀ g g', Agree g g' S → E g → E g') : Exposed T E := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let t := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  refine Exposed.of_coords t t hS hS ?_
  intro g g' hu hv
  apply stable
  intro z hz
  have he : t (e ⟨z,hz⟩) = z := congrArg Subtype.val (e.symm_apply_apply ⟨z,hz⟩)
  exact ⟨by simpa only [he] using hu (e ⟨z,hz⟩),
    by simpa only [he] using hv (e ⟨z,hz⟩)⟩

end Coordinates

section Events

variable {h : Perm (Fin n)} {g : Pair n} {x : Fin n} {a b : Signs (steps n)}

/-- A candidate and two labelled walks. Labels shared between the two
walks only need to be exposed once. -/
abbrev Record (n j : ℕ) (a b : Signs (steps n)) :=
  Vertices (Fin n) (expand j false) × Vertices (Fin n) (Word j a) × Vertices (Fin n) (Word j b)

def continuation (h : Perm (Fin n)) (g : Pair n) (j : ℕ) (x : Fin n)
    (a : Signs (steps n)) (P : Vertices (Fin n) (expand j false))
    (R : Vertices (Fin n) (Word j a)) :=
  R 0 = x ∧ Trace (first h g) (second h g) (2^j) (Word j a) R ∧
    ∀ i, 2^j ≤ i.val → R i ∉ univ.image P

def realises (h : Perm (Fin n)) (j : ℕ) (x : Fin n) (a b : Signs (steps n))
    (z : Record n j a b) (g : Pair n) :=
  z.1 0 = x ∧ Path (first h g) (second h g) (expand j false) z.1 ∧
    continuation h g j x a z.1 z.2.1 ∧ continuation h g j x b z.1 z.2.2 ∧
    z.2.1 (Fin.last (Word j a).length) = z.2.2 (Fin.last (Word j b).length)

private theorem cells (h : Perm (Fin n)) (j : ℕ) (x : Fin n) (a b : Signs (steps n))
    (g : Pair n) : pairEvent h j x a b g ↔ ∃ z ∈ univ, realises h j x a b z g := by
  have hlast (s : Signs (steps n)) (R : Vertices (Fin n) (Word j s))
      (hx : R 0 = x) (hR : Trace (first h g) (second h g) (2^j) (Word j s) R) :
      endRaw h g j x s = R (Fin.last (Word j s).length) := by
    rw [← hx]
    exact hR.last_eval
  constructor
  · rintro ⟨⟨P,hP,hp⟩, ⟨R,hR,hr,avoid⟩, ⟨S,hS,hs,away⟩, meet⟩
    rw [usedRaw_eq h g j x hP hp] at avoid away
    rw [hlast a R hR hr, hlast b S hS hs] at meet
    exact ⟨(P,R,S), mem_univ _, hP, hp, ⟨hR,hr,avoid⟩, ⟨hS,hs,away⟩, meet⟩
  · rintro ⟨⟨P,R,S⟩,_,hP,hp,⟨hR,hr,avoid⟩,⟨hS,hs,away⟩,meet⟩
    refine ⟨⟨P,hP,hp⟩, ⟨R,hR,hr,?_⟩, ⟨S,hS,hs,?_⟩, ?_⟩
    · rw [usedRaw_eq h g j x hP hp]
      exact avoid
    · rw [usedRaw_eq h g j x hP hp]
      exact away
    · rw [hlast a R hR hr, hlast b S hS hs]
      exact meet

private theorem unique {z z' : Record n j a b}
    (h1 : realises h j x a b z g) (h2 : realises h j x a b z' g) : z = z' := by
  obtain ⟨hx,hP,⟨hy,hR,_⟩,⟨hw,hS,_⟩,_⟩ := h1
  obtain ⟨hx',hP',⟨hy',hR',_⟩,⟨hw',hS',_⟩,_⟩ := h2
  exact Prod.ext (hP.unique hP' (hx.trans hx'.symm))
    (Prod.ext (hR.unique hR' (hy.trans hy'.symm)) (hS.unique hS' (hw.trans hw'.symm)))

def budget (j : ℕ) (a b : Signs (steps n)) :=
  ((expand j false).length+1) + ((Word j a).length+1) + ((Word j b).length+1)

/-- Expose a candidate together with two retained walks that finish at
the same letter. The walk with equal signs gives a single continuation. -/
theorem pair_exposed (h : Perm (Fin n)) (j : ℕ) (x : Fin n) (a b : Signs (steps n))
    (ht : budget j a b ≤ T) : Exposed T (pairEvent h j x a b) := by
  refine .partition univ (realises h j x a b) (cells h j x a b)
    (fun _ _ _ _ _ ha hb => unique ha hb) ?_
  rintro ⟨P,R,S⟩ _
  let E := univ.image P ∪ univ.image R ∪ univ.image S
  have hsize {r : ℕ} (f : Fin r ↪ Fin n) : (univ.image f).card ≤ r :=
    card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  have hE : E.card ≤ T := (card_union_le _ _).trans
    ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (hsize P) (hsize R)))
      (hsize S)).trans ht)
  refine exposed_on hE ?_
  rintro g g' eq ⟨hP,hp,⟨hR,hr,avoid⟩,⟨hS,hs,away⟩,meet⟩
  refine ⟨hP,eq.path ?_ hp,⟨hR,eq.trace ?_ hr,avoid⟩,⟨hS,eq.trace ?_ hs,away⟩,meet⟩
  · intro i
    exact mem_union_left _ (mem_union_left _ (mem_image_of_mem P (mem_univ i)))
  · intro i
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem R (mem_univ i)))
  · intro i
    exact mem_union_right _ (mem_image_of_mem S (mem_univ i))

end Events

theorem candidate_exposed (h : Perm (Fin n)) (j : ℕ) (x : Fin n)
    (ht : (expand j false).length+1 ≤ T) : Exposed T (fun g => goodRaw h g j x) := by
  let F := fun (P : Vertices (Fin n) (expand j false)) (g : Pair n) =>
    P 0 = x ∧ Path (first h g) (second h g) (expand j false) P
  refine .partition univ F ?_ ?_ ?_
  · intro g
    exact ⟨fun ⟨P,hP,hp⟩ => ⟨P,mem_univ _,hP,hp⟩, fun ⟨P,_,hP,hp⟩ => ⟨P,hP,hp⟩⟩
  · exact fun g P _ Q _ hp hq => hp.2.unique hq.2 (hp.1.trans hq.1.symm)
  · intro P _
    have hsize : (univ.image P).card ≤ T :=
      card_image_le.trans (by rwa [card_univ,Fintype.card_fin])
    exact exposed_on hsize fun _ _ eq hp =>
      ⟨hp.1, eq.path (fun i => mem_image_of_mem _ (mem_univ i)) hp.2⟩

theorem budget_le (hn : Diameter250.Tall n) {e : ℕ} (hj : j ≤ e)
    (a b : Signs (steps n)) : budget j a b ≤ NestExact.accuracy n e := by
  have hD : 2^j ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide) hj
  have hL (w : Signs (steps n)) :
      (Word j w).length ≤ 2 * (steps n+1) * 2^e := by
    have h := walk_length_le j true (signs w)
    rw [signs_length] at h
    exact h.trans (Nat.mul_le_mul_left _ hD)
  have hsum : budget j a b ≤ (4 * (steps n+1) + 4) * 2^e := by
    unfold budget
    rw [expand_length]
    have h₁ := hL a
    have h₂ := hL b
    have h₃ : 0 < (2:ℕ)^e := by positivity
    rw [Nat.add_mul, Nat.mul_assoc 4]
    rw [Nat.mul_assoc 2] at h₁ h₂
    omega
  have hbound : (steps n : ℝ) + 1 ≤ 20 * Real.log n + 1 := by
    have lp := hn.plus
    have he : steps n + 1 = ⌈20 * Real.log (n:ℝ)⌉₊ :=
      Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, he]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  refine hsum.trans ?_
  unfold NestExact.accuracy
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  rw [mul_right_comm (1000:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hn.long,hbound]) (by positivity)

section Transfer

variable {B : Finset (A n)} {e : ℕ}

/-- The remaining combinatorial estimates concern independent uniform
permutations. The one-continuation event is written as the diagonal case
of the two-continuation event. -/
structure Uniform (h : Perm (Fin n)) (e : ℕ) : Prop where
  single : ∀ j < e, ∀ x a,
    (1 - (n:ℝ)^(-0.18:ℝ)/1000) * uniform (fun g => goodRaw h g j x) ≤
      uniform (pairEvent h j x a a)
  double : ∀ j < e, ∀ x a b, a ≠ b →
    uniform (pairEvent h j x a b) ≤
      (1 + (n:ℝ)^(-0.18:ℝ)/1000) * (n:ℝ)⁻¹ * uniform (fun g => goodRaw h g j x)

private theorem restricted_eq (h : Perm (Fin n)) (μ : Babai.Law B)
    (j : ℕ) (x : Fin n) :
    (∑ g, restricted μ (Z h) j x g) = mixed μ (fun g => goodRaw h g j x) := by
  unfold mixed OrbitCount.event
  refine sum_congr rfl fun g _ => ?_
  have iff : x ∈ Z h g j ↔ goodRaw h (g.1.val,g.2.val) j x := by
    simp [Z, OrbitFreshPath.Good]
  by_cases hx : x ∈ Z h g j
  · rw [restricted, ite_eq_left hx, ite_eq_left (iff.mp hx)]
  · rw [restricted, ite_eq_right hx, ite_eq_right (mt iff.mpr hx)]

private theorem double_eq (h : Perm (Fin n)) (μ : Babai.Law B)
    (j : ℕ) (x : Fin n) (a b : Signs (steps n)) :
    (∑ g, if keep h g j x a ∧ keep h g j x b ∧ finish h g j x a = finish h g j x b
      then restricted μ (Z h) j x g else 0) = mixed μ (pairEvent h j x a b) := by
  unfold mixed OrbitCount.event
  refine sum_congr rfl fun g _ => ?_
  have iff : pairEvent h j x a b (g.1.val,g.2.val) ↔
      x ∈ Z h g j ∧ keep h g j x a ∧ keep h g j x b ∧ finish h g j x a = finish h g j x b := by
    simp only [pairEvent, Z, mem_filter, mem_univ, true_and]
    rfl
  by_cases hx : x ∈ Z h g j
  · rw [restricted, ite_eq_left hx]
    split
    · rename_i hy
      exact (ite_eq_left (iff.mpr ⟨hx,hy⟩)).symm
    · rename_i hy
      exact (ite_eq_right (fun h₀ => hy (iff.mp h₀).2)).symm
  · rw [restricted, ite_eq_right hx,
      ite_eq_right (fun h₀ => hx (iff.mp h₀).1)]
    split <;> rfl

private theorem single_eq (h : Perm (Fin n)) (μ : Babai.Law B)
    (j : ℕ) (x : Fin n) (a : Signs (steps n)) :
    (∑ g, if keep h g j x a then restricted μ (Z h) j x g else 0) =
      mixed μ (pairEvent h j x a a) := by
  simpa using double_eq h μ j x a a

theorem counts (hn : Diameter250.Tall n) {h : Perm (Fin n)} (μ : Babai.Law B)
    (ht : NestExact.accuracy n e + 2 ≤ n)
    (mix : μ.Mixes (Tuples n (NestExact.accuracy n e)) (n:ℝ)⁻¹)
    (u : Uniform h e) : Counts h μ e (Z h) (keep h) := by
  have m := OrbitMargins.margin hn (c := -0.18) le_rfl (by norm_num)
  have hE (j) (hj : j < e) (x : Fin n) (a : Signs (steps n)) :
      Exposed (NestExact.accuracy n e) (fun g => goodRaw h g j x) := by
    refine candidate_exposed h j x ?_
    have hs := budget_le hn hj.le a a
    unfold budget at hs
    omega
  refine ⟨fun g j _ x _ a ha => retained h g j x a ha, ?_, ?_⟩
  · intro j hj x a
    rw [single_eq, restricted_eq]
    have b := OrbitUniform.lower μ ht mix m (show (0:ℝ) ≤ 1 by norm_num)
      (pair_exposed h j x a a (budget_le hn hj.le a a)) (hE j hj x a)
      (by rw [mul_one]; exact u.single j hj x a)
    rw [mul_one] at b
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [m.pos])
      (OrbitUniform.nonneg μ _)) b
  · intro j hj x a b hab
    rw [double_eq, restricted_eq, div_eq_mul_inv _ (n:ℝ)]
    have d := OrbitUniform.upper μ ht mix m (show (0:ℝ) ≤ (n:ℝ)⁻¹ by positivity)
      (pair_exposed h j x a b (budget_le hn hj.le a b)) (hE j hj x a) (u.double j hj x a b hab)
    exact d.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [m.pos]) (by positivity)) (OrbitUniform.nonneg μ _))

end Transfer

end Six.OrbitTail
