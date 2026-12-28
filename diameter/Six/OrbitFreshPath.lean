import Six.NestExact
import Six.OrbitExpose

/-! Fresh letters for the nested construction, paper.tex lines 951–968.
The paths are indexed by time in the expanded word, in order of action. -/

noncomputable section
open Equiv Finset Babai.Alt
namespace Six.OrbitFreshPath
open NestChain NestAssembly NestPass

variable {α : Type*} {n : ℕ}

def End {m : ℕ} (P : Fin (m+1) ↪ α) (i : Fin m) (x : α) : Prop :=
  x = P i.castSucc ∨ x = P i.succ

/-- An injectively labelled path, with fixed ends, avoiding short cycles.
No endpoint of one edge is adjacent to an endpoint of a different edge
of the same colour. -/
structure Path (a b : Perm α) (w : List Letter) (P : Fin (w.length+1) ↪ α) : Prop where
  start : a (P 0) = P 0
  finish : a (P (Fin.last w.length)) = P (Fin.last w.length)
  step : ∀ i : Fin w.length, act a b (w.get i) (P i.castSucc) = P i.succ
  short : ∀ i : Fin w.length,
    act a b (w.get i) (act a b (w.get i) (P i.castSucc)) ≠ P i.castSucc
  spaced : ∀ i j : Fin w.length, i ≠ j → (w.get i).1 = (w.get j).1 →
    ∀ x, End P i x → ∀ y, End P j y → ∀ s : Bool, act a b ((w.get i).1,s) x ≠ y

abbrev Raw (n : ℕ) := Perm (Fin n) × Perm (Fin n)

def goodRaw (h : Perm (Fin n)) (g : Raw n) (j : ℕ) (x : Fin n) : Prop :=
  ∃ P : Fin ((expand j false).length+1) ↪ Fin n, P 0 = x ∧
    Path (g.1⁻¹ * h * g.1) (g.2⁻¹ * h * g.2) (expand j false) P

def Good (h : Perm (Fin n)) (g : A n × A n) (j : ℕ) (x : Fin n) : Prop :=
  goodRaw h (g.1.val, g.2.val) j x

open scoped Classical in
def Z (h : Perm (Fin n)) (g : A n × A n) (j : ℕ) : Finset (Fin n) :=
  univ.filter (Good h g j)

def usedRaw (h : Perm (Fin n)) (g : Raw n) (j : ℕ) (x : Fin n) : Finset (Fin n) :=
  univ.image fun i : Fin ((expand j false).length+1) =>
    eval (g.1⁻¹ * h * g.1) (g.2⁻¹ * h * g.2) ((expand j false).take i.val) x

def used (h : Perm (Fin n)) (g : A n × A n) (j : ℕ) (x : Fin n) : Finset (Fin n) :=
  usedRaw h (g.1.val, g.2.val) j x

variable {a b : Perm α} {w : List Letter} {P Q : Fin (w.length+1) ↪ α}

/-- Determinism for every prefix of the expanded word. -/
theorem Path.prefix_eval (hp : Path a b w P) (i : Fin (w.length+1)) :
    eval a b (w.take i.val) (P 0) = P i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [Fin.val_succ, List.take_succ_eq_append_getElem i.isLt, eval_append, Perm.mul_apply]
    rw [show eval a b (w.take i.val) (P 0) = P i.castSucc from ih]
    simpa only [eval, one_mul, List.get_eq_getElem] using hp.step i

theorem Path.unique (hp : Path a b w P) (hq : Path a b w Q) (h : P 0 = Q 0) : P = Q := by
  apply Function.Embedding.ext
  intro i
  rw [← hp.prefix_eval i, ← hq.prefix_eval i, h]

theorem Path.last_eval (hp : Path a b w P) : eval a b w (P 0) = P (Fin.last w.length) := by
  simpa using hp.prefix_eval (Fin.last w.length)

theorem usedRaw_eq (h : Perm (Fin n)) (g : Raw n) (j : ℕ) (x : Fin n)
    {P : Fin ((expand j false).length+1) ↪ Fin n} (h0 : P 0 = x)
    (hp : Path (g.1⁻¹ * h * g.1) (g.2⁻¹ * h * g.2) (expand j false) P) :
    usedRaw h g j x = univ.image P := by
  subst x
  exact image_congr fun i _ => hp.prefix_eval i

theorem valid (h : Perm (Fin n)) (g : A n × A n) (j : ℕ) (x : Fin n)
    (hx : x ∈ Z h g j) : Candidate (colour h left g) (colour h right g) j x := by
  classical
  obtain ⟨P, rfl, hp⟩ := (mem_filter.mp hx).2
  have e : stage (colour h left g) (colour h right g) j (P 0) =
      P (Fin.last (expand j false).length) := by
    have ev := hp.last_eval
    rw [eval_expand, signed] at ev
    exact ev
  unfold Candidate
  rw [e]
  refine ⟨hp.start, hp.finish, fun he => ?_⟩
  have hz : (expand j false).length = 0 := congrArg Fin.val (P.injective he)
  have := expand_length j false
  omega

/-- At every internal vertex of an alternating word, both colours occur.
At the endpoints the missing colour is determined by the initial and
terminal phases of the word. -/
private theorem incidence {c d : Bool} (hw : Alternates c w d) (e : Bool)
    (t : ℕ) (ht : t ≤ w.length) :
    (t = 0 ∧ e ≠ c) ∨ (t = w.length ∧ e = d) ∨
    ∃ i : Fin w.length, (w.get i).1 = e ∧ (t = i.val ∨ t = i.val + 1) := by
  induction w generalizing c t with
  | nil =>
    change t ≤ 0 at ht
    change c = d at hw
    by_cases he : e = c
    · exact Or.inr (Or.inl ⟨Nat.eq_zero_of_le_zero ht, he.trans hw⟩)
    · exact Or.inl ⟨Nat.eq_zero_of_le_zero ht, he⟩
  | cons a w ih =>
    change a.1 = c ∧ Alternates (!c) w d at hw
    cases t with
    | zero =>
      by_cases he : e = c
      · exact Or.inr (Or.inr ⟨⟨0, by simp⟩, hw.1.trans he.symm, Or.inl rfl⟩)
      · exact Or.inl ⟨rfl, he⟩
    | succ t =>
      rcases ih hw.2 t (Nat.le_of_succ_le_succ ht) with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨i, hi, h⟩
      · have he' : e = c := by cases c <;> cases e <;> simp_all
        exact Or.inr (Or.inr ⟨⟨0, by simp⟩, hw.1.trans he'.symm, Or.inr rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, he⟩)
      · exact Or.inr (Or.inr ⟨i.succ, hi, by simp only [Fin.val_succ]; omega⟩)

theorem incident (hw : Alternates true w false) (P : Fin (w.length+1) ↪ α)
    (e : Bool) (t : Fin (w.length+1)) :
    (e = false ∧ (P t = P 0 ∨ P t = P (Fin.last w.length))) ∨
    ∃ i : Fin w.length, (w.get i).1 = e ∧ End P i (P t) := by
  rcases incidence hw e t.val (Nat.le_of_lt_succ t.isLt) with
    ⟨ht, he⟩ | ⟨ht, he⟩ | ⟨i, hi, h⟩
  · exact Or.inl ⟨by cases e <;> simp_all, Or.inl (congrArg P (Fin.ext ht))⟩
  · exact Or.inl ⟨he, Or.inr (congrArg P (Fin.ext ht))⟩
  · refine Or.inr ⟨i, hi, ?_⟩
    exact h.imp (fun h => congrArg P (Fin.ext h)) (fun h => congrArg P (Fin.ext h))

private theorem signed_fixed {u : Perm α} {x : α} (s : Bool) (hu : u x = x) :
    signed u s x = x := by
  cases s
  · exact hu
  · exact u.symm_apply_eq.mpr hu.symm

theorem Path.moves (hp : Path a b w P) (i : Fin w.length) {x : α} (hx : End P i x) :
    (if (w.get i).1 then b else a) x ≠ x := by
  intro hf
  have he : act a b (w.get i) x = x := signed_fixed _ hf
  have hn : P i.castSucc ≠ P i.succ := fun h => by
    have h' : i.val = i.val + 1 := congrArg Fin.val (P.injective h)
    omega
  rcases hx with rfl | rfl
  · exact hn (he.symm.trans (hp.step i))
  · exact hn ((act a b (w.get i)).injective ((hp.step i).trans he.symm))

/-- Only the two endpoints of the prescribed path can carry first-colour loops. -/
theorem Path.fixed_ends (hp : Path a b w P) (hw : Alternates true w false)
    (t : Fin (w.length+1)) (ht : a (P t) = P t) :
    P t = P 0 ∨ P t = P (Fin.last w.length) := by
  rcases incident hw P false t with ⟨_, he⟩ | ⟨i, hi, he⟩
  · exact he
  · apply (hp.moves i he _).elim
    rw [hi]
    exact ht

/-- In the candidate second moment, at most one further candidate lies on
an already exposed candidate path, including the prescribed endpoints. -/
theorem near (h : Perm (Fin n)) (g : A n × A n) (j : ℕ) (x : Fin n)
    (hx : x ∈ Z h g j) : ((Z h g j) ∩ used h g j x).card ≤ 2 := by
  classical
  obtain ⟨P, h0, hp⟩ := (mem_filter.mp hx).2
  refine le_trans (b := ({P 0, P (Fin.last (expand j false).length)} : Finset (Fin n)).card)
    (card_le_card ?_) ?_
  · intro z hz
    obtain ⟨hz, hu⟩ := mem_inter.mp hz
    unfold used at hu
    rw [usedRaw_eq h _ j x h0 hp] at hu
    obtain ⟨t, _, rfl⟩ := mem_image.mp hu
    have he := hp.fixed_ends (expand_alternates j false) t (valid h g j _ hz).1
    simpa only [mem_insert, mem_singleton] using he
  · exact (card_insert_le _ _).trans (by simp)

private theorem fixed_of_signed {u : Perm α} {x : α} (s : Bool)
    (hu : signed u s x = x) : u x = x := by
  cases s
  · exact hu
  · exact (u.symm_apply_eq.mp hu).symm

/-- Reversing the sign of any one step immediately leaves the exposed
path. The opposite neighbour cannot be on another edge of the same colour,
on the chosen edge, or at an endpoint fixed by the first colour. -/
theorem Path.escape (hp : Path a b w P) (hw : Alternates true w false)
    (i : Fin w.length) :
    act a b ((w.get i).1, !(w.get i).2) (P i.castSucc) ∉ Set.range P := by
  let c := (w.get i).1
  let s := !(w.get i).2
  let u := act a b (c,s)
  have hm : u (P i.castSucc) ≠ P i.castSucc := fun h =>
    hp.moves i (Or.inl rfl) (fixed_of_signed s h)
  rintro ⟨t, ht⟩
  change P t = u (P i.castSucc) at ht
  rcases incident hw P c t with ⟨hc, hloop⟩ | ⟨d, hd, he⟩
  · have hf : a (P t) = P t := by
      rcases hloop with h | h
      · rw [h, hp.start]
      · rw [h, hp.finish]
    have hu : u (P t) = P t := by
      unfold u
      rw [hc]
      exact signed_fixed s hf
    exact hm (ht.symm.trans (u.injective (hu.trans ht)))
  · by_cases h : i = d
    · subst d
      rcases he with h | h
      · exact hm (ht.symm.trans h)
      · have hn : (w.get i).2 ≠ s := by unfold s; cases (w.get i).2 <;> decide
        apply opposite_ne (if c then b else a) (w.get i).2 s (P i.castSucc) hn (hp.short i)
        exact (hp.step i).trans (h.symm.trans ht)
    · exact hp.spaced i d h hd.symm _ (Or.inl rfl) _ he s ht.symm

/-- The inverse block agrees with the positive block up to the central
letter, and then escapes the occupied set (paper.tex line 968). -/
theorem Path.central_escape (j : ℕ) {P : Fin ((expand j false).length+1) ↪ α}
    (hp : Path a b (expand j false) P) :
    eval a b (wing j true false ++ [(axis j true,true)]) (P 0) ∉ Set.range P := by
  have split : expand j false =
      wing j true false ++ (axis j true,false) :: wing j true true := block_split j true false
  let i : Fin (expand j false).length := ⟨(wing j true false).length, by
    rw [split, List.length_append, List.length_cons]
    omega⟩
  have hc : ((expand j false).get i) = (axis j true,false) := by
    rw [List.get_eq_getElem]
    change (expand j false)[(wing j true false).length]'i.isLt = _
    simp [split, List.getElem_append_right]
  have he : (expand j false).take i.val = wing j true false := by
    change (expand j false).take (wing j true false).length = _
    rw [split, List.take_left]
  have hprefix := hp.prefix_eval i.castSucc
  rw [Fin.val_castSucc, he] at hprefix
  have hn := hp.escape (expand_alternates j false) i
  rw [hc] at hn
  rw [eval_append, eval, eval, one_mul, Perm.mul_apply, hprefix]
  exact hn

theorem escape (h : Perm (Fin n)) (g : A n × A n) (j : ℕ) (x : Fin n)
    (hx : x ∈ Z h g j) :
    eval (colour h left g) (colour h right g) (wing j true false ++ [(axis j true,true)]) x
      ∉ used h g j x := by
  classical
  obtain ⟨P, h0, hp⟩ := (mem_filter.mp hx).2
  unfold used
  rw [usedRaw_eq h _ j x h0 hp]
  intro hu
  obtain ⟨t, _, ht⟩ := mem_image.mp hu
  exact hp.central_escape j ⟨t, by rw [h0]; exact ht⟩

/-! Exposure of one or two candidate paths (paper.tex lines 955–962).
All tests on a path only require the two assignments at its own vertices,
including the short-cycle test and the spacing test. -/

private theorem conjugate_iff {h g k : Perm α} {x y : α}
    (hx : g x = k x) (hy : g y = k y) :
    (g⁻¹ * h * g) x = y ↔ (k⁻¹ * h * k) x = y := by
  change g.symm (h (g x)) = y ↔ k.symm (h (k x)) = y
  rw [g.symm_apply_eq, k.symm_apply_eq, hx, hy]

theorem Path.transfer {h : Perm (Fin n)} {g g' : Raw n}
    {P : Fin (w.length+1) ↪ Fin n}
    (hp : Path (g.1⁻¹ * h * g.1) (g.2⁻¹ * h * g.2) w P)
    (h₁ : ∀ i, g.1 (P i) = g'.1 (P i)) (h₂ : ∀ i, g.2 (P i) = g'.2 (P i)) :
    Path (g'.1⁻¹ * h * g'.1) (g'.2⁻¹ * h * g'.2) w P := by
  have ha (u : Letter) (i l : Fin (w.length+1)) :
      act (g.1⁻¹ * h * g.1) (g.2⁻¹ * h * g.2) u (P i) = P l ↔
      act (g'.1⁻¹ * h * g'.1) (g'.2⁻¹ * h * g'.2) u (P i) = P l := by
    rcases u with ⟨c,s⟩
    cases c <;> cases s
    · exact conjugate_iff (h₁ i) (h₁ l)
    · simp only [act, signed, Bool.false_eq_true, ↓reduceIte, Perm.inv_eq_iff_eq]
      exact eq_comm.trans ((conjugate_iff (h := h) (h₁ l) (h₁ i)).trans eq_comm)
    · exact conjugate_iff (h₂ i) (h₂ l)
    · simp only [act, signed, ↓reduceIte, Perm.inv_eq_iff_eq]
      exact eq_comm.trans ((conjugate_iff (h := h) (h₂ l) (h₂ i)).trans eq_comm)
  have hs (i : Fin w.length) := (ha (w.get i) i.castSucc i.succ).mp (hp.step i)
  refine ⟨(conjugate_iff (h₁ 0) (h₁ 0)).mp hp.start,
    (conjugate_iff (h₁ _) (h₁ _)).mp hp.finish, hs, ?_, ?_⟩
  · intro i
    have hshort := hp.short i
    rw [hp.step i] at hshort
    rw [hs i]
    exact (ha _ _ _).not.mp hshort
  · intro i l hil he x hx y hy s
    have hn := hp.spaced i l hil he x hx y hy s
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      exact (ha _ _ _).not.mp hn

open OrbitExpose

/-- Testing the occupied set alongside the good-path condition costs
no extra exposed coordinates. -/
theorem exposed_with (h : Perm (Fin n)) (j : ℕ) (x : Fin n)
    (D : Finset (Fin n) → Prop) {T : ℕ} (hT : 2*2^j ≤ T) :
    Exposed T (fun g => goodRaw h g j x ∧ D (usedRaw h g j x)) := by
  let R := fun (P : Fin ((expand j false).length+1) ↪ Fin n) (g : Raw n) =>
    P 0 = x ∧ Path (g.1⁻¹ * h * g.1) (g.2⁻¹ * h * g.2) (expand j false) P ∧ D (univ.image P)
  refine .partition univ R ?_ ?_ ?_
  · intro g
    constructor
    · rintro ⟨⟨P,h0,hp⟩,hd⟩
      rw [usedRaw_eq h g j x h0 hp] at hd
      exact ⟨P,mem_univ _,h0,hp,hd⟩
    · rintro ⟨P,_,h0,hp,hd⟩
      rw [usedRaw_eq h g j x h0 hp]
      exact ⟨⟨P,h0,hp⟩,hd⟩
  · rintro g P _ Q _ ⟨h0,hp,_⟩ ⟨h1,hq,_⟩
    exact hp.unique hq (h0.trans h1.symm)
  · intro P _
    have ht : (expand j false).length+1 ≤ T := (expand_length j false).le.trans hT
    refine .of_coords P P ht ht ?_
    rintro g g' h₁ h₂ ⟨h0,hp,hd⟩
    exact ⟨h0, Path.transfer (g := g) (g' := g') hp h₁ h₂,hd⟩

theorem exposed (h : Perm (Fin n)) (j : ℕ) (x : Fin n) {T : ℕ} (hT : 2*2^j ≤ T) :
    Exposed T (fun g => goodRaw h g j x) :=
  (exposed_with h j x (fun _ => True) hT).congr (by simp)

/-- The two paths may meet after their starts. The coordinate bound
therefore applies to the complete off-path part of the second moment. -/
theorem exposed_two (h : Perm (Fin n)) (j : ℕ) (x y : Fin n)
    {T : ℕ} (hT : 4*2^j ≤ T) :
    Exposed T (fun g => goodRaw h g j x ∧ goodRaw h g j y ∧ y ∉ usedRaw h g j x) := by
  have h₁ := exposed_with h j x (fun U => y ∉ U) (le_refl (2*2^j))
  have h₂ := exposed h j y (le_refl (2*2^j))
  apply ((h₁.inter h₂).mono (show 2*2^j + 2*2^j ≤ T by omega)).congr
  intro g
  exact ⟨fun ⟨⟨hx,hu⟩,hy⟩ => ⟨hx,hy,hu⟩,fun ⟨hx,hy,hu⟩ => ⟨⟨hx,hu⟩,hy⟩⟩

end Six.OrbitFreshPath
