import Ten.CubeRows
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Ten.RowMoves
import Mathlib.LinearAlgebra.Span.Basic

/-!
# One free coordinate of a harmonic tuple

If a row is harmonic and invariant under permutations fixing a set A
pointwise, averaging in one free coordinate replaces the row by a sum
of values with one more entry in A. The only price is the ratio between
the number of choices inside and outside A.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X : Type*} [Fintype I] [Fintype X]

def out (A : Finset X) (x : I ↪ X) := (univ.filter fun i => x i ∉ A).card

def line (x : I ↪ X) (i : I) :=
  univ.filter fun y : I ↪ X => ∀ j, j ≠ i → y j = x j

theorem along {x y : I ↪ X} {i : I} (hy : y ∈ line x i) :
    ∀ j, j ≠ i → y j = x j := (mem_filter.mp hy).2

theorem startLine (x : I ↪ X) (i : I) : x ∈ line x i := by simp [line]

theorem alongEq {x y : I ↪ X} {i : I} (hy : y ∈ line x i) :
    act (swap (x i) (y i)) x = y := by
  refine Function.Embedding.ext fun j => ?_
  change swap (x i) (y i) (x j) = y j
  by_cases e : j = i
  · rw [e,swap_apply_left]
  rw [swap_apply_of_ne_of_ne (x.injective.ne e)
    (by rw [← along hy j e];exact y.injective.ne e),along hy j e]

theorem oneLess {A : Finset X} {x y : I ↪ X} {i : I} (h : x i ∉ A)
    (hy : y ∈ line x i) (hit : y i ∈ A) :
    out A y + 1 = out A x := by
  have e : (univ.filter fun j => x j ∉ A) = insert i (univ.filter fun j => y j ∉ A) := by
    ext j
    by_cases a : j = i
    · simp [a,h]
    simp [a,along hy j a]
  unfold out
  rw [e,card_insert_of_notMem (by simp [hit])]

theorem injectLine (x : I ↪ X) (i : I) :
    Set.InjOn (fun y : I ↪ X => y i) (line x i) := by
  intro y hy z hz e
  rw [← alongEq hy,← alongEq hz]
  change y i = z i at e
  rw [e]

theorem lineZero {f : Row I X} (hf : Pure f) (x : I ↪ X) (i : I) :
    ∑ y ∈ line x i, f y = 0 := by
  let u := fun y : I ↪ X => if y ∈ line x i then (1:ℝ) else 0
  have h : Ignores i u := by
    intro y z e
    have a : y ∈ line x i ↔ z ∈ line x i := by
      simp only [line,mem_filter,mem_univ,true_and]
      exact ⟨fun p j hj => (e _ hj).symm.trans (p _ hj),
        fun p j hj => (e _ hj).trans (p _ hj)⟩
    simp only [u,a]
  simpa [u,← sum_filter] using hf i u h

omit [Fintype X] in
theorem outZero {A : Finset X} {x : I ↪ X} (h : out A x = 0) :
    Fintype.card I ≤ A.card := by
  have e := card_eq_zero.mp h
  rw [← card_univ]
  refine card_le_card_of_injOn x ?_ x.injective.injOn
  intro i _
  by_contra miss
  have a : i ∈ (univ.filter fun j => x j ∉ A) := mem_filter.mpr ⟨mem_univ _,miss⟩
  rw [e] at a
  exact notMem_empty _ a

end Ten.Reload
end

/-!
## Counting free choices in a row
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X : Type*} [Fintype I] [Fintype X]

def hit (A : Finset X) (x : I ↪ X) (i : I) := (line x i).filter fun y => y i ∈ A
def free (A : Finset X) (x : I ↪ X) (i : I) := (line x i).filter fun y => y i ∉ A

theorem hitCard (A : Finset X) (x : I ↪ X) (i : I) :
    (hit A x i).card ≤ A.card := by
  apply card_le_card_of_injOn (fun y : I ↪ X => y i)
  · exact fun _ hy => (mem_filter.mp hy).2
  · exact (injectLine x i).mono (fun y hy => (mem_filter.mp hy).1)

theorem here {A : Finset X} {x : I ↪ X} {i : I} (h : x i ∉ A) :
    0 < (free A x i).card :=
  card_pos.mpr ⟨x,mem_filter.mpr ⟨startLine x i,h⟩⟩

theorem freeCard (A : Finset X) (x : I ↪ X) (i : I) :
    Fintype.card X ≤ (free A x i).card + A.card + Fintype.card I := by
  let B := univ.map x
  let C := free A x i
  have cover : (univ : Finset X) ⊆ C.image (fun y => y i) ∪ A ∪ B := by
    intro a _
    by_cases ha : a ∈ A
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr ha)))
    by_cases hb : a ∈ B
    · exact mem_union.mpr (.inr hb)
    refine mem_union.mpr (.inl (mem_union.mpr (.inl ?_)))
    let y := act (swap (x i) a) x
    have e : y i = a := swap_apply_left _ _
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,by rwa [e]⟩,e⟩
    · intro j hj
      exact swap_apply_of_ne_of_ne (x.injective.ne hj)
        (fun h => hb (mem_map.mpr ⟨j,mem_univ _,h⟩))
  have sz := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ,show B.card = Fintype.card I by simp [B]] at sz
  exact sz.trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _)) _)

theorem hitSum {A : Finset X} {x : I ↪ X} {i : I} {f : Row I X} (hf : Pure f)
    (h : x i ∉ A)
    (sym : ∀ a b, a ∉ A → b ∉ A → ∀ y, f (act (swap a b) y) = f y) :
    (free A x i).card * f x = -∑ y ∈ hit A x i, f y := by
  have e : ∑ y ∈ free A x i, f y = (free A x i).card * f x := by
    refine Eq.trans (sum_congr rfl (g:=fun _ => f x) ?_) ?_
    · intro y hy
      obtain ⟨l,a⟩ := mem_filter.mp hy
      exact (congrArg f (alongEq l)).symm.trans (sym _ _ h a _)
    · simp
  rw [← e,eq_neg_iff_add_eq_zero,add_comm]
  exact (sum_filter_add_sum_filter_not (line x i) (fun y => y i ∈ A) f).trans (lineZero hf x i)

end Ten.Reload
end

/-!
## A harmonic function fixed by a pointwise stabilizer

The bound has two uses. It vanishes identically when fewer letters
are fixed than there are slots, and otherwise gives a geometric
bound according to the number of entries outside the fixed set.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X : Type*} [Fintype I] [Fintype X]

def Stable (A : Finset X) (f : Row I X) :=
  ∀ a b, a ∉ A → b ∉ A → ∀ y, f (act (swap a b) y) = f y

theorem oneFree {f : Row I X} (hf : Pure f) {A : Finset X} (sym : Stable A f)
    {x : I ↪ X} {i : I} (h : x i ∉ A) {q B : ℝ} (hB : 0 ≤ B)
    (ratio : (A.card:ℝ) ≤ (free A x i).card * q)
    (small : ∀ y, out A y + 1 = out A x → |f y| ≤ B) :
    |f x| ≤ q * B := by
  have a : 0 < ((free A x i).card:ℝ) := by exact_mod_cast here h
  apply le_of_mul_le_mul_left _ a
  rw [← abs_of_pos a,← abs_mul,hitSum hf h sym,abs_neg,abs_of_pos a,← mul_assoc]
  calc
    _ ≤ ∑ y ∈ hit A x i, |f y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ hit A x i, B := sum_le_sum fun y hy =>
      small y (oneLess h (mem_filter.mp hy).1 (mem_filter.mp hy).2)
    _ = ((hit A x i).card:ℝ)*B := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (hitCard _ _ _)).trans ratio) hB

theorem stabilized {f : Row I X} (hf : Pure f) {A : Finset X} (sym : Stable A f)
    {q M : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ M)
    (ratio : ∀ (x : I ↪ X) i, x i ∉ A → (A.card:ℝ) ≤ (free A x i).card * q)
    (bound : ∀ y, out A y = 0 → |f y| ≤ M) (x : I ↪ X) :
    |f x| ≤ q^(out A x) * M := by
  generalize e : out A x = k
  induction k generalizing x with
  | zero => simpa only [pow_zero,one_mul] using bound x e
  | succ k ih =>
    have p : 0 < out A x := by omega
    obtain ⟨i,hi⟩ := card_pos.mp p
    have a : x i ∉ A := (mem_filter.mp hi).2
    rw [pow_succ',mul_assoc]
    exact oneFree hf sym a (by positivity) (ratio _ _ a) fun y b => ih y (by omega)

theorem stableZero {f : Row I X} (hf : Pure f) {A : Finset X} (sym : Stable A f)
    (few : A.card < Fintype.card I) : f = 0 := by
  funext x
  have ratio : ∀ (z : I ↪ X) i, z i ∉ A → (A.card:ℝ) ≤ (free A z i).card * (A.card:ℝ) :=
    fun _ _ h => le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr (here h))
  have e := stabilized hf sym (Nat.cast_nonneg _) le_rfl ratio
    (fun y h => (few.not_ge (outZero h)).elim) x
  simpa using e

theorem stableTenth {f : Row I X} (hf : Pure f) {A : Finset X} (sym : Stable A f)
    (few : 11*A.card + Fintype.card I ≤ Fintype.card X)
    {M : ℝ} (hm : 0 ≤ M) (bound : ∀ y, |f y| ≤ M) (x : I ↪ X) :
    |f x| ≤ (1/10:ℝ)^(out A x) * M := by
  refine stabilized hf sym (by norm_num) hm ?_ (fun y _ => bound y) x
  intro y i _
  have h : 10 * A.card ≤ (free A y i).card := by have := freeCard A y i;omega
  have h' : 10 * (A.card:ℝ) ≤ (free A y i).card := by exact_mod_cast h
  linarith only [h']

end Ten.Reload
end

/-!
## Prescribing images and the upper harmonic layers

An indicator prescribing at most b images acts as zero on a harmonic
row with more than b slots. This uses only the permutations fixing
the output letters of the prescription, with no representation theory.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r : ℕ} {I X : Type*} [Fintype I] [Fintype X]

abbrev Query (X : Type*) (b : ℕ) :=
  Σ r : Fin (b+1), (Fin r.val ↪ X) × (Fin r.val ↪ X)

def point (x y : Fin r ↪ X) (g : Perm X) : ℝ :=
  if act g x = y then 1 else 0

def observe (a : Query X b) := point a.2.1 a.2.2

def visible (X : Type*) (b : ℕ) : Submodule ℝ (Perm X → ℝ) :=
  Submodule.span ℝ (Set.range (observe (X:=X) (b:=b)))

omit [Fintype X] in
theorem pointMem (x y : Fin r ↪ X) (h : r ≤ b) : point x y ∈ visible X b :=
  Submodule.subset_span ⟨⟨⟨r,by omega⟩,x,y⟩,rfl⟩

omit [Fintype X] [Fintype I] in
theorem actProd (a g : Perm X) (x : I ↪ X) :
    act (a*g) x = act a (act g x) := rfl

omit [Fintype X] [Fintype I] in
theorem unact (a g : Perm X) (x : I ↪ X) :
    act (a*g).symm (act a x) = act g.symm x :=
  Function.Embedding.ext fun j => congrArg g.symm (a.symm_apply_apply (x j))

omit [Fintype X] in
theorem pointFixed (x y : Fin r ↪ X) {a : Perm X} (e : act a y = y) (g : Perm X) :
    point x y (a*g) = point x y g := by
  have h : act (a*g) x = y ↔ act g x = y :=
    ⟨fun h => (act a).injective (h.trans e.symm),fun h => by rw [actProd,h,e]⟩
  simp only [point,h]

omit [Fintype I] in
theorem pointStable (x y : Fin r ↪ X) (u : Row I X) :
    Stable (univ.map y) (op (point x y) id I u) := by
  intro a b ha hb v
  let p := swap a b
  have e : act p y = y := by
    refine Function.Embedding.ext fun j => ?_
    exact swap_apply_of_ne_of_ne (fun h => ha (mem_map.mpr ⟨_,mem_univ j,h⟩))
      (fun h => hb (mem_map.mpr ⟨_,mem_univ j,h⟩))
  symm
  exact Fintype.sum_equiv (Equiv.mulLeft p) (fun g => point x y g * u (act g.symm v))
    (fun g => point x y g * u (act g.symm (act p v))) fun g => by
      change _ = point x y (p*g) * u (act (p*g).symm (act p v))
      rw [pointFixed x y e,unact]

theorem pointZero (x y : Fin r ↪ X) {u : Row I X} (hu : Pure u)
    (high : r < Fintype.card I) :
    op (point x y) id I u = 0 :=
  stableZero (on_space (point x y) id I u hu) (pointStable x y u) (by simpa using high)

theorem visibleZero {p : Perm X → ℝ} (hp : p ∈ visible X b)
    {u : Row I X} (hu : Pure u) (high : b < Fintype.card I) :
    op p id I u = 0 := by
  induction hp using Submodule.span_induction with
  | mem f h =>
    obtain ⟨a,rfl⟩ := h
    exact pointZero a.2.1 a.2.2 hu (by have := a.1.isLt;omega)
  | zero => ext z;simp [op]
  | add f g _ _ hf hg =>
    funext z
    simpa only [op, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,add_mul,
      sum_add_distrib,Pi.zero_apply,add_zero] using
      congrArg₂ (·+·) (congrFun hf z) (congrFun hg z)
  | smul a f _ hf =>
    funext z
    simpa only [op,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
      mul_assoc,← mul_sum,Pi.zero_apply,mul_zero] using congrArg (a * ·) (congrFun hf z)

end Ten.Reload
end

#print axioms Ten.Reload.lineZero
#print axioms Ten.Reload.outZero
#print axioms Ten.Reload.hitCard
#print axioms Ten.Reload.freeCard
#print axioms Ten.Reload.hitSum
#print axioms Ten.Reload.stableZero
#print axioms Ten.Reload.stableTenth
#print axioms Ten.Reload.pointZero
#print axioms Ten.Reload.visibleZero
