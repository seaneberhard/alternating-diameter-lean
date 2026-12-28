import Six.NestBranchBase
import Six.NestDiagram
import Six.NestDegree

/-!
# The component graph of a pair of signed tours

Paper.tex lines 917–929. Vertices of each colour are the connected
components for the jumps of that colour, and letters are the edges.
There are at most 6b incidences at vertices of degree greater than two.
-/

noncomputable section
open Equiv Finset Classical
namespace Six.NestGraph
open NestPattern NestBranch NestDiagram

section Degrees
variable {X Y : Type*} [Fintype X] [Fintype Y]

def fibre (f : X → Y) (y : Y) := univ.filter fun x => f x = y

def heavy (f : X → Y) := univ.filter fun x => 3 ≤ (fibre f (f x)).card

theorem ends (f : X → Y) (hf : Function.Surjective f)
    (neighbor : ∀ x, ∃ y, x ≠ y ∧ f x = f y) :
    (heavy f).card + 6 * Fintype.card Y ≤ 3 * Fintype.card X := by
  have deg (y : Y) : 2 ≤ (fibre f y).card := by
    obtain ⟨x,rfl⟩ := hf y
    obtain ⟨z,hz,he⟩ := neighbor x
    exact one_lt_card.mpr ⟨x,by simp [fibre],z,by simp [fibre,he],hz⟩
  have atY (y : Y) : ((heavy f).filter (fun x => f x = y)).card + 6 ≤
      3 * (univ.filter (fun x => f x = y)).card := by
    by_cases hi : 3 ≤ (fibre f y).card
    · have hle := card_le_card (filter_subset_filter (fun x => f x = y) (subset_univ (heavy f)))
      unfold fibre at hi
      omega
    · have he : ((heavy f).filter (fun x => f x = y)) = ∅ := by
        ext x
        simp only [mem_filter,heavy,mem_univ,true_and,notMem_empty,iff_false]
        rintro ⟨h,rfl⟩
        exact hi h
      rw [he,card_empty]
      have h := deg y
      unfold fibre at h
      omega
  have sum := sum_le_sum (s := univ) fun y _ => atY y
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_comm _ 6,← Finset.mul_sum,
    ← card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x)),
    ← card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x)), card_univ] at sum
  exact sum

omit [Fintype Y] in
theorem unique_other (f : X → Y) {x y z : X} (low : x ∉ heavy f)
    (xy : x ≠ y) (xz : x ≠ z) (fy : f x = f y) (fz : f x = f z) : y = z := by
  by_contra ne
  have sub : ({x,y,z} : Finset X) ⊆ fibre f (f x) := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl <;> simp [fibre,← fy,← fz]
  have h : 3 ≤ (fibre f (f x)).card := by
    simpa [xy,xz,ne] using card_le_card sub
  exact low (mem_filter.mpr ⟨mem_univ _,h⟩)

end Degrees

variable {q r n : ℕ} [NeZero q] (s : Script q) (P : Pattern r q)

def E (P : Pattern r q) := Nat.card (Quotient P)

def index (P : Pattern r q) : Pos r q → Fin (E P) :=
  fun x => Finite.equivFin (Quotient P) (Quotient.mk P x)

omit [NeZero q] in
lemma index_eq (x y : Pos r q) : index P x = index P y ↔ P.r x y := by
  unfold index
  exact (Finite.equivFin _).injective.eq_iff.trans (Quotient.eq)

omit [NeZero q] in
lemma onto : Function.Surjective (index P) := by
  intro i
  obtain ⟨z,hz⟩ := (Finite.equivFin (Quotient P)).surjective i
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  exact ⟨x,hz⟩

omit [NeZero q] in
lemma edges : E P ≤ r * q := by
  simpa [Pos] using Fintype.card_le_of_surjective _ (onto P)

def rules (c : Bool) : Jumps (E P) :=
  fun i j d => ∃ x, colour s x = c ∧ index P (prev x) = i ∧ index P x = j ∧ jump s x = d

def comp (c : Bool) := Quot.mk (adj (rules s P c))

lemma edge (x : Pos r q) :
    comp s P (colour s x) (index P (prev x)) = comp s P (colour s x) (index P x) :=
  Quot.sound ⟨jump s x,x,rfl,rfl,rfl,rfl⟩

def V := vertices (rules s P false) + vertices (rules s P true)

def excess := E P - V s P

def Realised (s : Script q) (P : Pattern r q) : Prop :=
  ∃ (n : ℕ) (A B : Perm (Fin n)) (w : Pos r q → Fin n),
    (∀ x y, P.r x y ↔ w x = w y) ∧ Function.Injective (fun a => w (a,0)) ∧
    ∀ a, Follows A B s (fun i => w (a,i))

omit [NeZero q] in
lemma eq_label (x y : Pos r q) :
    label P x = label P y ↔ index P x = index P y :=
  (label_eq _ _ _).trans (index_eq P x y).symm

def nxt (x : Pos r q) : Pos r q := (x.1,x.2+1)
@[simp] lemma prev_nxt (x : Pos r q) : prev (nxt x) = x := by simp [prev,nxt]
@[simp] lemma nxt_prev (x : Pos r q) : nxt (prev x) = x := by simp [prev,nxt]

lemma move (real : Realised s P) (x : Pos r q) :
    index P (prev x) ≠ index P x := by
  obtain ⟨_,_,_,w,hw,_,h⟩ := real
  rw [Ne,index_eq,hw]
  have t := (h x.1 (prev x).2).2.1
  simpa [prev] using t

theorem many (real : Realised s P) (c : Bool) :
    (heavy (comp s P c)).card + 6 * vertices (rules s P c) ≤ 3 * E P := by
  have : Finite (Quot (adj (rules s P c))) :=
    Finite.of_surjective (comp s P c) Quot.mk_surjective
  let := Fintype.ofFinite (Quot (adj (rules s P c)))
  rw [vertices,Nat.card_eq_fintype_card]
  refine (ends (comp s P c) Quot.mk_surjective ?_).trans_eq (by rw [Fintype.card_fin])
  intro i
  obtain ⟨x,rfl⟩ := onto P i
  by_cases hc : colour s x = c
  · refine ⟨index P (prev x), (move s P real x).symm,?_⟩
    rw [← hc]
    exact (edge s P x).symm
  · have he : colour s (nxt x) = c := by
      have b := s.alternates (prev x).2
      change s.colour (prev x).2 ≠ c at hc
      rw [show (prev x).2 + 1 = x.2 by simp [prev]] at b
      simp only [colour,prev_nxt,b]
      revert hc
      cases s.colour (prev x).2 <;> cases c <;> decide
    have mv := move s P real (nxt x)
    have ed := edge s P (nxt x)
    rw [prev_nxt] at mv ed
    rw [he] at ed
    exact ⟨index P (nxt x),mv,ed⟩

lemma volume (real : Realised s P) : V s P + excess s P = E P := by
  have x := many s P real true
  have y := many s P real false
  unfold excess V
  omega

def reprP (i : Fin (E P)) := label P ((onto P i).choose)

omit [NeZero q] in
lemma repr_index (x : Pos r q) : reprP P (index P x) = label P x :=
  (eq_label P _ _).mpr (onto P _).choose_spec

omit [NeZero q] in
lemma index_repr (i : Fin (E P)) : index P (reprP P i) = i := by
  obtain ⟨x,rfl⟩ := onto P i
  rw [repr_index,index_eq]
  exact label_rel P x

def high (c : Bool) :=
  (heavy (comp s P c)).image (fun i => (c,reprP P i))

def H := high s P false ∪ high s P true

lemma size (real : Realised s P) : (H s P).card ≤ 6 * excess s P := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_image_le (s := heavy (comp s P false)))
    (card_image_le (s := heavy (comp s P true)))).trans
  have x := many s P real true
  have y := many s P real false
  unfold excess V
  omega

lemma high_iff (c d : Bool) (x : Pos r q) :
    (c,label P x) ∈ high s P d ↔ d = c ∧ index P x ∈ heavy (comp s P d) := by
  rw [high, mem_image]
  constructor
  · rintro ⟨i,hi,h⟩
    obtain ⟨e,e'⟩ := Prod.mk.inj h
    have hi' := congrArg (index P) e'
    rw [index_repr,show index P (label P x) = index P x from
      (index_eq P _ _).mpr (label_rel P x)] at hi'
    exact ⟨e,hi' ▸ hi⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_,h,by rw [repr_index]⟩

lemma mem_H (c : Bool) (x : Pos r q) :
    (c,label P x) ∈ H s P ↔ index P x ∈ heavy (comp s P c) := by
  rw [H,mem_union,high_iff,high_iff]
  cases c <;> simp

lemma symmetric (x : Pos r q) :
    (colour s x,label P (prev x)) ∈ H s P ↔ (colour s x,label P x) ∈ H s P := by
  simp only [mem_H,heavy,mem_filter,mem_univ,true_and,edge]

lemma step {A B : Perm (Fin n)} {w : Pos r q → Fin n}
    (h : ∀ a, Follows A B s (fun i => w (a,i))) (x : Pos r q) :
    ((if colour s x then B else A)^jump s x) (w (prev x)) = w x := by
  have a : ((if s.colour (prev x).2 then B else A)^s.jump (prev x).2)
      (w (prev x)) = w (nxt (prev x)) := (h x.1 (prev x).2).1
  rw [nxt_prev] at a
  exact a


theorem valid (real : Realised s P) : Valid s (excess s P) P (H s P) := by
  refine ⟨size s P real,?_,?_,symmetric s P,?_,?_,?_⟩
  · intro a h
    rcases mem_union.mp h with h|h <;>
      obtain ⟨i,_,rfl⟩ := mem_image.mp h <;> simp [reprP]
  · intro x
    rw [Ne,eq_label]
    exact move s P real x
  · intro x y hc low
    rw [mem_H] at low
    simp only [eq_label]
    have e := edge s P y
    rw [← hc] at e
    constructor
    · intro he
      exact unique_other _ low (move s P real x) (by rw [he]; exact move s P real y)
        (edge s P x) (by rw [he]; exact e)
    · intro he
      exact unique_other _ low (move s P real x) (by rw [he]; exact (move s P real y).symm)
        (edge s P x) (by rw [he]; exact e.symm)
  · obtain ⟨_,A,B,w,hw,_,h⟩ := real
    intro x y hc hj
    simp only [label_eq,hw]
    intro he
    rw [← step s h x,← step s h y,hc,hj,he]
  · intro x y hc low
    rw [symmetric,mem_H] at low
    simp only [eq_label]
    intro he
    have e := edge s P y
    rw [← hc] at e
    exact unique_other _ low (move s P real x).symm (by rw [he]; exact (move s P real y).symm)
      (edge s P x).symm (by rw [he]; exact e.symm)

theorem cycle (real : Realised s P) (zero : excess s P = 0) : Cycle s P := by
  have val := valid s P real
  rw [zero] at val
  obtain ⟨_,A,B,w,hw,start,h⟩ := real
  exact NestDegree.of_valid hw start h val


open Babai.Alt

theorem recover {A B : Perm (Fin n)} {w : Pos r q → Fin n}
    (hw : ∀ x y, P.r x y ↔ w x = w y)
    (h : ∀ a, Follows A B s (fun i => w (a,i))) :
    ∃ y : Tuples n (E P), (∀ x, y (index P x) = w x) ∧
      ∀ c : Bool, Fits (rules s P c) (if c then B else A) y := by
  let y : Tuples n (E P) := ⟨fun i => w (reprP P i),by
    intro i j e
    have eq := (index_eq P _ _).mpr ((hw _ _).mpr e)
    rwa [index_repr,index_repr] at eq⟩
  have eq (x) : y (index P x) = w x := by
    change w (reprP P (index P x)) = _
    rw [repr_index]
    exact (hw _ _).mp (label_rel P x)
  refine ⟨y,eq,?_⟩
  rintro c i j d ⟨x,rfl,rfl,rfl,rfl⟩
  rw [eq,eq]
  exact step s h x

end Six.NestGraph

#print axioms Six.NestGraph.valid
#print axioms Six.NestGraph.recover
