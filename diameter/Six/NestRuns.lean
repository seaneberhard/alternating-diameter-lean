import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Coincidence patterns of two simple paths

Paper.tex lines 970–975. Record a matched pair of vertices by their two
indices. Neighbouring matches can form a forward or a backward common edge.
Within each maximal run the direction is constant, by simplicity of the paths.
-/

noncomputable section
namespace Six.NestRuns
open Finset Classical

abbrev Point (L : ℕ) := Fin (L+1) × Fin (L+1)
abbrev Reln (L : ℕ) := Finset (Point L)
abbrev Edge (L : ℕ) := Fin L × Fin L

variable {L p q : ℕ} {R : Reln L}

def matchesOf {α : Type*} [DecidableEq α] (X Y : Fin (L+1) ↪ α) : Reln L :=
  univ.filter fun e => X e.1 = Y e.2

@[simp] theorem mem_matchesOf {α : Type*} [DecidableEq α] (X Y : Fin (L+1) ↪ α)
    (i j : Fin (L+1)) : (i,j) ∈ matchesOf X Y ↔ X i = Y j := by simp [matchesOf]

def E (R : Reln L) : Finset (Edge L) :=
  univ.filter fun e =>
    ((e.1.castSucc,e.2.castSucc) ∈ R ∧ (e.1.succ,e.2.succ) ∈ R) ∨
    ((e.1.castSucc,e.2.succ) ∈ R ∧ (e.1.succ,e.2.castSucc) ∈ R)

@[simp] theorem mem_E (R : Reln L) (i j : Fin L) :
    (i,j) ∈ E R ↔ ((i.castSucc,j.castSucc) ∈ R ∧ (i.succ,j.succ) ∈ R) ∨
      ((i.castSucc,j.succ) ∈ R ∧ (i.succ,j.castSucc) ∈ R) := by simp [E]

structure Valid (p q : ℕ) (R : Reln L) : Prop where
  left : ∀ {i j k}, (i,j) ∈ R → (i,k) ∈ R → j = k
  right : ∀ {i j k}, (i,j) ∈ R → (k,j) ∈ R → i = k
  lt : p < q
  le : q ≤ L
  diag : ∀ i : Fin (L+1), i.val ≤ p ∨ q ≤ i.val → (i,i) ∈ R
  gapL : ∀ i : Fin (L+1), i.val = p+1 → (i,i) ∉ R
  gapR : ∀ i : Fin (L+1), i.val+1 = q → (i,i) ∉ R

def hits (R : Reln L) := R.card - (E R).card - 1



def Next (x y : Point L) : Prop :=
  x.1.val + 1 = y.1.val ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)

def incoming (R : Reln L) := R.filter fun y => ∃ x ∈ R, Next x y

def starts (R : Reln L) := R \ incoming R

theorem mem_starts (R : Reln L) (y : Point L) :
    y ∈ starts R ↔ y ∈ R ∧ ∀ x ∈ R, ¬ Next x y := by
  simp only [starts, incoming, mem_sdiff, mem_filter, not_and, not_exists]
  tauto

theorem Valid.first (h : Valid p q R) {x y : Point L} (hx : x ∈ R) (hy : y ∈ R)
    (e : x.1.val = y.1.val) : x = y := by
  have he : x.1 = y.1 := Fin.ext e
  exact Prod.ext he (h.left (show (y.1,x.2) ∈ R by rw [← he]; exact hx) hy)

theorem Valid.second (h : Valid p q R) {x y : Point L} (hx : x ∈ R) (hy : y ∈ R)
    (e : x.2.val = y.2.val) : x = y := by
  have he : x.2 = y.2 := Fin.ext e
  exact Prod.ext (h.right (show (x.1,y.2) ∈ R by rw [← he]; exact hx) hy) he

private def Links (e : Edge L) (x y : Point L) : Prop :=
  x.1.val = e.1.val ∧ e.2.val = min x.2.val y.2.val ∧ Next x y

private theorem endpoints (e : Edge L) (he : e ∈ E R) :
    ∃ x ∈ R, ∃ y ∈ R, Links e x y := by
  rcases e with ⟨i,j⟩
  rcases (mem_E R i j).mp he with he | he
  · exact ⟨_,he.1,_,he.2,by simp [Links,Next]⟩
  · exact ⟨_,he.1,_,he.2,by simp [Links,Next]⟩

private theorem edge_of_next {x y : Point L} (hx : x ∈ R) (hy : y ∈ R)
    (h : Next x y) : ∃ e ∈ E R, e.1.val = x.1.val := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp only [Next] at h
  let i : Fin L := ⟨a.val, by omega⟩
  have ha : a = i.castSucc := rfl
  have hc : c = i.succ := Fin.ext h.1.symm
  rcases h.2 with h | h
  · let j : Fin L := ⟨b.val, by omega⟩
    have hb : b = j.castSucc := rfl
    have hd : d = j.succ := Fin.ext h.symm
    refine ⟨(i,j), (mem_E _ _ _).mpr (.inl ?_), rfl⟩
    rw [← ha,← hb,← hc,← hd]
    exact ⟨hx,hy⟩
  · let j : Fin L := ⟨d.val, by omega⟩
    have hd : d = j.castSucc := rfl
    have hb : b = j.succ := Fin.ext h.symm
    refine ⟨(i,j), (mem_E _ _ _).mpr (.inr ?_), rfl⟩
    rw [← ha,← hb,← hc,← hd]
    exact ⟨hx,hy⟩

theorem Valid.incoming_card (h : Valid p q R) : (incoming R).card = (E R).card := by
  choose x hx y hy hl using fun e (he : e ∈ E R) => endpoints e he
  symm
  apply card_bij y
  · exact fun e he => mem_filter.mpr ⟨hy _ _,x e he,hx _ _,(hl e he).2.2⟩
  · intro e he f hf eq
    obtain ⟨ae,be,ce,_⟩ := hl e he
    obtain ⟨af,bf,cf,_⟩ := hl f hf
    rw [eq] at ce be
    have xx := h.first (hx e he) (hx f hf) (by omega)
    rw [xx] at be
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (be.trans bf.symm))
  · intro b hb
    obtain ⟨hb,a,ha,nxt⟩ := mem_filter.mp hb
    obtain ⟨e,he,ht⟩ := edge_of_next ha hb nxt
    have fie := (hl e he).1
    have fie' := (hl e he).2.2.1
    exact ⟨e,he,h.first (hy e he) hb (by have := nxt.1; omega)⟩

theorem Valid.starts_card (h : Valid p q R) : (starts R).card = R.card - (E R).card := by
  have hs : incoming R ⊆ R := filter_subset _ _
  rw [starts,card_sdiff_of_subset hs,h.incoming_card]


theorem Valid.start_zero (h : Valid p q R) : (0,0) ∈ starts R := by
  refine (mem_starts R _).mpr ⟨h.diag 0 (.inl (Nat.zero_le _)), ?_⟩
  intro x _ hn
  have hx : x.1.val + 1 = 0 := hn.1
  omega

theorem Valid.start_q (h : Valid p q R) (b : Fin (L+1)) (hb : b.val = q) :
    (b,b) ∈ starts R := by
  refine (mem_starts R _).mpr ⟨h.diag b (.inr hb.ge), ?_⟩
  rintro ⟨i,j⟩ hij hn
  simp only [Next,hb] at hn
  rcases hn with ⟨hi,hj | hj⟩
  · have he : i = j := Fin.ext (by omega)
    subst j
    exact h.gapR i hi hij
  · have he := h.right hij (h.diag j (.inr (by omega)))
    omega

private theorem Valid.start_pair (h : Valid p q R) :
    ∃ b : Fin (L+1), b.val = q ∧ (0,0) ≠ (b,b) ∧
      ({(0,0),(b,b)} : Reln L) ⊆ starts R := by
  let b : Fin (L+1) := ⟨q, Nat.lt_succ_of_le h.le⟩
  have hne : (0,0) ≠ (b,b) := by
    intro he
    have ht : (0 : Fin (L+1)) = b := congrArg Prod.fst he
    have : 0 = q := congrArg Fin.val ht
    have := h.lt
    omega
  refine ⟨b,rfl,hne,?_⟩
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact h.start_zero
  · rw [mem_singleton.mp hx]
    exact h.start_q b rfl

theorem Valid.pos (h : Valid p q R) : 1 ≤ hits R := by
  obtain ⟨b,_,hne,hsub⟩ := h.start_pair
  have hc := card_le_card hsub
  rw [card_pair hne,h.starts_card] at hc
  unfold hits
  omega

theorem Valid.balance (h : Valid p q R) : R.card = (E R).card + hits R + 1 := by
  have hp := h.pos
  unfold hits at *
  omega

private theorem Valid.middle_start (h : Valid p q R) {i j : Fin (L+1)} (hij : (i,j) ∈ R)
    (hi : p < i.val) (hi' : i.val < q) :
    ∃ x ∈ starts R, p < x.1.val ∧ x.1.val < q := by
  let T := R.filter fun x => p < x.1.val ∧ x.1.val < q
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := exists_min_image T (fun x => x.1.val)
    ⟨(i,j),mem_filter.mpr ⟨hij,hi,hi'⟩⟩
  obtain ⟨hab,ha,ha'⟩ := mem_filter.mp hab
  change p < a.val at ha
  change a.val < q at ha'
  have hb : p < b.val := by
    by_contra! hb
    have := h.right hab (h.diag b (.inl hb))
    omega
  refine ⟨(a,b),(mem_starts R _).mpr ⟨hab,?_⟩,ha,ha'⟩
  rintro ⟨c,d⟩ hcd hn
  simp only [Next] at hn
  by_cases hc : p < c.val
  · have t : (c,d) ∈ T := mem_filter.mpr ⟨hcd,hc,by change c.val < q; omega⟩
    have le : a.val ≤ c.val := hmin _ t
    omega
  · have he := h.left hcd (h.diag c (.inl (by omega)))
    have eq : a = b := Fin.ext (by omega)
    subst b
    exact h.gapL a (by omega) hab

/-- With only two runs, every match belongs to the common prefix or suffix. -/
theorem Valid.one (h : Valid p q R) (hh : hits R = 1) (i j : Fin (L+1)) :
    (i,j) ∈ R ↔ i = j ∧ (i.val ≤ p ∨ q ≤ i.val) := by
  constructor
  · intro hij
    have hi : i.val ≤ p ∨ q ≤ i.val := by
      by_contra! he
      obtain ⟨x,hx,hlo,hhi⟩ := h.middle_start hij he.1 he.2
      obtain ⟨b,hb,hne,hsub⟩ := h.start_pair
      have eq : ({(0,0),(b,b)} : Reln L) = starts R := by
        apply eq_of_subset_of_card_le hsub
        rw [card_pair hne,h.starts_card]
        unfold hits at hh
        omega
      rw [← eq,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp_all only [Fin.val_zero] <;> omega
    exact ⟨h.left (h.diag i hi) hij, hi⟩
  · rintro ⟨rfl,hi⟩
    exact h.diag i hi


/-! A run is specified by its starting point, a slope bit and the first
coordinate of its end. Equal coordinates in the second path would force
equal coordinates in the first, so a reversal within a run is impossible. -/

def Slope (x y : Point L) (s : Bool) : Prop :=
  if s then y.2.val + x.1.val = x.2.val + y.1.val
  else y.2.val + y.1.val = x.2.val + x.1.val

def Span (R : Reln L) (x : Point L) (s : Bool) (t : Fin (L+1)) : Prop :=
  x.1.val ≤ t.val ∧ ∀ i : Fin (L+1), x.1.val ≤ i.val → i.val ≤ t.val →
    ∃ j, (i,j) ∈ R ∧ Slope x (i,j) s

private theorem point_span {x : Point L} (hx : x ∈ R) (s : Bool) :
    Span R x s x.1 := by
  refine ⟨le_rfl,fun i hi hi' => ?_⟩
  have e : i = x.1 := Fin.ext (le_antisymm hi' hi)
  subst i
  exact ⟨x.2,hx,by cases s <;> simp [Slope]⟩

private theorem Valid.on_span (h : Valid p q R) {x y : Point L} {s : Bool}
    {t : Fin (L+1)} (hr : Span R x s t) (hy : y ∈ R)
    (lo : x.1.val ≤ y.1.val) (hi : y.1.val ≤ t.val) : Slope x y s := by
  obtain ⟨j,hj,hs⟩ := hr.2 y.1 lo hi
  have e : (y.1,j) = y := h.first hj hy rfl
  exact e ▸ hs

private theorem Valid.advance (h : Valid p q R) {x w y : Point L} {s : Bool}
    (hx : x ∈ R) (hw : w ∈ R) (hy : y ∈ R)
    (hn : Next w y) (hr : Span R x s w.1) :
    ∃ s', Span R x s' y.1 := by
  have hs : ∃ s', Span R x s' w.1 ∧ Slope x y s' := by
    by_cases e : x.1.val = w.1.val
    · have he := h.first hx hw e
      subst w
      rcases hn with ⟨a,b | b⟩
      · exact ⟨true,point_span hx _,by simp only [Slope,ite_true]; omega⟩
      · exact ⟨false,point_span hx _,by simp only [Slope,Bool.false_eq_true,ite_false]; omega⟩
    have hw' := h.on_span hr hw hr.1 le_rfl
    have hlt := lt_of_le_of_ne hr.1 e
    let i : Fin (L+1) := ⟨w.1.val-1,by omega⟩
    have hi : i.val + 1 = w.1.val := by dsimp [i]; omega
    obtain ⟨j,hj,hj'⟩ := hr.2 i (by omega) (by omega)
    have ne : j.val ≠ y.2.val := by
      intro hjy
      have he := h.second hj hy hjy
      have eq : i.val = y.1.val := congrArg (fun z : Point L => z.1.val) he
      have := hn.1
      omega
    refine ⟨s,hr,?_⟩
    cases s <;> simp only [Slope,Bool.false_eq_true,ite_false,ite_true] at hw' hj' ⊢ <;>
      unfold Next at hn <;> omega
  obtain ⟨s',hr',hs'⟩ := hs
  have e := hn.1
  have le := hr'.1
  refine ⟨s',by omega,fun i hi hi' => ?_⟩
  by_cases he : i = y.1
  · subst i
    exact ⟨y.2,hy,hs'⟩
  exact hr'.2 i hi (by omega)

theorem Valid.cover (h : Valid p q R) (y : Point L) (hy : y ∈ R) :
    ∃ x ∈ starts R, ∃ s, Span R x s y.1 := by
  induction d : y.1.val using Nat.strong_induction_on generalizing y with
  | ind d ih =>
    by_cases he : y ∈ incoming R
    · obtain ⟨_,w,hw,hn⟩ := mem_filter.mp he
      obtain ⟨x,hx,s,hs⟩ := ih w.1.val (by have := hn.1; omega) w hw rfl
      exact ⟨x,hx,h.advance (mem_sdiff.mp hx).1 hw hy hn hs⟩
    · exact ⟨y,mem_sdiff.mpr ⟨hy,he⟩,false,point_span hy _⟩


abbrev Record (L : ℕ) := Point L × (Bool × Fin (L+1))

def includes (c : Record L) (y : Point L) : Prop :=
  c.1.1.val ≤ y.1.val ∧ y.1.val ≤ c.2.2.val ∧ Slope c.1 y c.2.1

private theorem longest (R : Reln L) (x : ↥(starts R)) :
    ∃ b : Bool × Fin (L+1), Span R x.val b.1 b.2 ∧
      ∀ s t, Span R x.val s t → t.val ≤ b.2.val := by
  let T := univ.filter fun a : Bool × Fin (L+1) => Span R x.val a.1 a.2
  have ht : (false,x.val.1) ∈ T :=
    mem_filter.mpr ⟨mem_univ _,point_span (mem_sdiff.mp x.property).1 false⟩
  obtain ⟨b,hb,hm⟩ := exists_max_image T (fun a => a.2.val) ⟨_,ht⟩
  exact ⟨b,(mem_filter.mp hb).2,fun s t h => hm (s,t) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

def record (R : Reln L) (x : ↥(starts R)) : Record L :=
  (x.val,(longest R x).choose)

theorem Valid.read (h : Valid p q R) (y : Point L) :
    y ∈ R ↔ ∃ x : ↥(starts R), includes (record R x) y := by
  constructor
  · intro hy
    obtain ⟨a,ha,s,hs⟩ := h.cover y hy
    let x : ↥(starts R) := ⟨a,ha⟩
    obtain ⟨hr,hm⟩ := (longest R x).choose_spec
    exact ⟨x,hs.1,hm _ _ hs,h.on_span hr hy hs.1 (hm _ _ hs)⟩
  · rintro ⟨x,hlo,hhi,hs⟩
    have hspan : Span R (record R x).1 (record R x).2.1 (record R x).2.2 :=
      (longest R x).choose_spec.1
    obtain ⟨k,hk,hk'⟩ := hspan.2 y.1 hlo hhi
    have he : k = y.2 := by
      apply Fin.ext
      unfold Slope at hk' hs
      simp only at hk'
      split at hk' <;> split at hs <;> first | contradiction | omega
    subst k
    exact hk

private theorem code_count (S : Finset (Reln L)) (p q t : ℕ)
    (hs : ∀ R ∈ S, Valid p q R ∧ hits R = t) :
    S.card ≤ (2*(L+1))^(4*(t+1)) := by
  have cardinal (A : ↥S) : Fintype.card ↥(starts A.val) = t+1 := by
    obtain ⟨h,ht⟩ := hs A.val A.property
    rw [Fintype.card_coe,h.starts_card]
    have := h.balance
    omega
  let enum (A : ↥S) := (Fintype.equivFinOfCardEq (cardinal A)).symm
  let code (A : ↥S) (i : Fin (t+1)) := record A.val (enum A i)
  have read (A : ↥S) (y : Point L) : y ∈ A.val ↔ ∃ i, includes (code A i) y := by
    rw [(hs A.val A.property).1.read]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨i,rfl⟩ := (enum A).surjective x
      exact ⟨i,hx⟩
    · exact fun ⟨i,hi⟩ => ⟨enum A i,hi⟩
  have inj : Function.Injective code := by
    intro A B h
    apply Subtype.ext
    ext y
    rw [read,read,h]
  have bound := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool,Record,Point] at bound
  refine bound.trans ?_
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have le : L+1 ≤ 2*(L+1) := by omega
  calc
    _ ≤ (2*(L+1))^2 * (2*(L+1))^2 := by
      simp only [sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul le le)
        (Nat.mul_le_mul (by omega) le)
    _ = _ := by ring

/-- At one hit there is exactly one possible intersection relation.
At more hits encode one start and one maximal segment per run. -/
theorem count (S : Finset (Reln L)) (p q t : ℕ)
    (hs : ∀ R ∈ S, Valid p q R ∧ hits R = t) :
    S.card ≤ if t = 1 then 1 else (2*(L+1))^(4*(t+1)) := by
  split
  · rename_i h
    subst t
    apply card_le_one.mpr
    intro R hR T hT
    obtain ⟨hr,hr'⟩ := hs R hR
    obtain ⟨ht,ht'⟩ := hs T hT
    ext ⟨i,j⟩
    exact (hr.one hr' i j).trans (ht.one ht' i j).symm
  · exact code_count S p q t hs

end Six.NestRuns
