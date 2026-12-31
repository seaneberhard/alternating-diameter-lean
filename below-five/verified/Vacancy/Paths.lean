import Actions.Zones

/-!
# A path with two return edges

Consider a symmetric irreflexive relation E on a finite set A. If
every point has more than k+2 neighbours, there is a simple path
with a return edge to its initial point from the end and from a
second position strictly between the first step and the last.
-/
open Finset
open scoped Classical
noncomputable section
namespace Vacancy
variable {Ω : Type*} {A : Finset Ω} {E : Ω → Ω → Prop} {h i j : ℕ}

def nbr (E : Ω → Ω → Prop) (A : Finset Ω) (x : Ω) := A.filter (E x)

structure Line (A : Finset Ω) (E : Ω → Ω → Prop) (x : ℕ → Ω) (h : ℕ) : Prop where
  hit : ∀ i ≤ h, x i ∈ A
  inj : ∀ i ≤ h, ∀ j ≤ h, x i = x j → i=j
  step : ∀ i < h, E (x i) (x (i+1))

variable {x : ℕ → Ω}

theorem Line.take (l : Line A E x h) (le : j ≤ h) : Line A E x j :=
  ⟨fun a ha => l.hit a (ha.trans le),
   fun a ha b hb => l.inj a (ha.trans le) b (hb.trans le),
   fun a ha => l.step a (ha.trans_le le)⟩

theorem Line.length (l : Line A E x h) : h < A.card := by
  have inj : Set.InjOn x (↑(range (h+1))) := by
    intro i hi j hj
    exact l.inj _ (Nat.le_of_lt_succ (mem_range.mp hi)) _ (Nat.le_of_lt_succ (mem_range.mp hj))
  have sub : (range (h+1)).image x ⊆ A := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact l.hit _ (Nat.le_of_lt_succ (mem_range.mp hi))
  have t := card_le_card sub
  rwa [card_image_of_injOn inj,card_range] at t

def addFirst (z : Ω) (x : ℕ → Ω) : ℕ → Ω
  | 0 => z
  | i+1 => x i

theorem Line.more (l : Line A E x h) {z : Ω} (a : z ∈ A) (link : E z (x 0))
    (new : ∀ i ≤ h, x i ≠ z) : Line A E (addFirst z x) (h+1) := by
  constructor
  · intro i hi
    cases i with
    | zero => exact a
    | succ i => exact l.hit i (by omega)
  · intro i hi j hj eq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact (new j (by omega) eq.symm).elim
    | succ i =>
      cases j with
      | zero => exact (new i (by omega) eq).elim
      | succ j => exact congrArg Nat.succ (l.inj i (by omega) j (by omega) eq)
  · intro i hi
    cases i with
    | zero => exact link
    | succ i => exact l.step i (by omega)

theorem longest (sym : ∀ a b, E a b → E b a) (ne : A.Nonempty) :
    ∃ x h, Line A E x h ∧ ∀ z ∈ nbr E A (x 0), ∃ i ≤ h, x i=z := by
  let lengths := (range A.card).filter fun h => ∃ x, Line A E x h
  have good : lengths.Nonempty := by
    obtain ⟨z,hz⟩ := ne
    exact ⟨0,mem_filter.mpr ⟨mem_range.mpr (card_pos.mpr ⟨_,hz⟩),fun _ => z,
      fun _ _ => hz,by intros; omega,by intros; omega⟩⟩
  let h := lengths.max' good
  obtain ⟨x,l⟩ : ∃ x, Line A E x h := (mem_filter.mp (max'_mem lengths good)).2
  refine ⟨x,h,l,?_⟩
  intro z hz
  by_contra! bad
  obtain ⟨az,e⟩ := mem_filter.mp hz
  have q := l.more az (sym _ _ e) bad
  have c : h+1 ∈ lengths := mem_filter.mpr ⟨mem_range.mpr q.length,_,q⟩
  have b : h+1 ≤ h := le_max' lengths _ c
  omega

theorem returns {k : ℕ} (sym : ∀ a b, E a b → E b a)
    (irr : ∀ a, ¬E a a) (ne : A.Nonempty) (high : ∀ a ∈ A, k+2 < (nbr E A a).card) :
    ∃ x i j, Line A E x j ∧ 2 ≤ i ∧ i < j ∧ k+2 ≤ j ∧
      E (x i) (x 0) ∧ E (x j) (x 0) := by
  obtain ⟨x,h,l,all⟩ := longest sym ne
  let V := nbr E A (x 0)
  let I := (range (h+1)).filter fun i => E (x 0) (x i)
  have many : k+2 < V.card := high _ (l.hit 0 (by omega))
  have cover : V ⊆ I.image x := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := all _ hz
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp hz).2⟩,rfl⟩
  have size := (card_le_card cover).trans card_image_le
  have big : I.Nonempty := card_pos.mp (by omega)
  let j := I.max' big
  have hj : j ∈ I := max'_mem _ _
  have maxi : ∀ a ∈ I, a ≤ j := fun a ha => le_max' I _ ha
  have gap : k+2 ≤ j := by
    have sub : I ⊆ range (j+1) := fun t ht => mem_range.mpr (Nat.lt_succ_of_le (maxi _ ht))
    have c := card_le_card sub
    rw [card_range] at c
    omega
  have second : ∃ i ∈ I, 2 ≤ i ∧ i < j := by
    by_contra! miss
    have sub : I ⊆ {1,j} := by
      intro i hi
      have no : i ≠ 0 := fun e => irr _ (by simpa [e] using (mem_filter.mp hi).2)
      have a := maxi i hi
      have b := miss i hi
      simp only [mem_insert,mem_singleton]
      omega
    have few := card_le_card sub
    have ab := card_insert_le 1 ({j} : Finset ℕ)
    rw [card_singleton] at ab
    omega
  obtain ⟨i,hi,lo,lt⟩ := second
  exact ⟨x,i,j,l.take (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)),lo,lt,gap,
    sym _ _ (mem_filter.mp hi).2,sym _ _ (mem_filter.mp hj).2⟩

#print axioms returns
end Vacancy
end
