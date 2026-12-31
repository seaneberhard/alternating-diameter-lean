import Ten.ConjugacyQuadratic
import Mathlib.Logic.Equiv.Embedding
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.GroupTheory.Perm.Finite

/-!
# Writing an ordered tuple as a prefix and a suffix

For an injective tuple the suffix takes values in the complement
of the image of the prefix. No independence assumption on the
two parts is used.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X : Type*} [Fintype I] [Fintype J] [Fintype X]

abbrev Rest (x : I ↪ X) := ↥(Set.range x)ᶜ

abbrev cut : (I ⊕ J ↪ X) ≃ (Σ x : I ↪ X, J ↪ Rest x) :=
  sumEmbeddingEquivSigmaEmbeddingRestricted

def join (x : I ↪ X) (y : J ↪ Rest x) := cut.symm ⟨x,y⟩

omit [Fintype I] [Fintype J] [Fintype X] in
theorem cutL (z : I ⊕ J ↪ X) (i : I) :
    (cut z).1 i = z (.inl i) := rfl

omit [Fintype I] [Fintype J] [Fintype X] in
theorem cutR (z : I ⊕ J ↪ X) (j : J) :
    ((cut z).2 j).val = z (.inr j) := rfl

omit [Fintype I] [Fintype J] [Fintype X] in
theorem joinL (x : I ↪ X) (y : J ↪ Rest x) (i : I) :
    join x y (.inl i) = x i := rfl

omit [Fintype I] [Fintype J] [Fintype X] in
theorem joinR (x : I ↪ X) (y : J ↪ Rest x) (j : J) :
    join x y (.inr j) = (y j).val := rfl

omit [Fintype I] [Fintype J] [Fintype X] in
theorem recover (z : I ⊕ J ↪ X) : join (cut z).1 (cut z).2 = z := cut.symm_apply_apply _

def slice (f : Row (I ⊕ J) X) (x : I ↪ X) : Row J (Rest x) := fun y => f (join x y)

theorem separateSum (f : Row (I ⊕ J) X) :
    ∑ z, f z = ∑ x, ∑ y, f (join x y) := by
  rw [← Fintype.sum_sigma' (fun x y => f (join x y))]
  exact Fintype.sum_equiv cut _ _ fun z => (congrArg f (recover z)).symm

theorem separateE (f : Row (I ⊕ J) X) : E f = ∑ x, E (slice f x) :=
  separateSum (fun z => f z ^ 2)

theorem restCard (x : I ↪ X) : Fintype.card (Rest x) = Fintype.card X - Fintype.card I := by
  rw [Fintype.card_compl_set,Fintype.card_range x]

def liftSlice (x : I ↪ X) (u : Row J (Rest x)) (z : I ⊕ J ↪ X) : ℝ :=
  if e : (cut z).1 = x then u (e ▸ (cut z).2) else 0

omit [Fintype J] [Fintype X] in
theorem liftJoin (x : I ↪ X) (u : Row J (Rest x)) (y : J ↪ Rest x) :
    liftSlice x u (join x y) = u y := by
  unfold liftSlice join
  rw [Equiv.apply_symm_apply]
  simp

omit [Fintype J] [Fintype X] in
theorem liftOther {a x : I ↪ X} (h : a ≠ x) (u : Row J (Rest x)) (y : J ↪ Rest a) :
    liftSlice x u (join a y) = 0 := by
  simp [liftSlice,join,h]

omit [Fintype J] [Fintype X] in
theorem liftIgnores (x : I ↪ X) {u : Row J (Rest x)} {i : J} (h : Ignores i u) :
    Ignores (.inr i) (liftSlice x u) := by
  intro z z' e
  have a : (cut z).1 = (cut z').1 :=
    Function.Embedding.ext fun j => e (.inl j) (by simp)
  rw [← recover z,← recover z']
  generalize hb : cut z = b at *
  generalize hc : cut z' = c at *
  obtain ⟨b,y⟩ := b
  obtain ⟨c,v⟩ := c
  change b = c at a
  subst c
  by_cases k : b = x
  · subst b
    rw [liftJoin,liftJoin]
    apply h
    intro j hj
    apply Subtype.ext
    have d := e (.inr j) (by simpa using hj)
    rw [← cutR,← cutR z',hb,hc] at d
    exact d
  rw [liftOther k,liftOther k]

theorem pureSlice {f : Row (I ⊕ J) X} (hf : Pure f) (x : I ↪ X) :
    Pure (slice f x) := by
  intro i u hu
  have h := hf _ _ (liftIgnores x hu)
  rw [separateSum, sum_eq_single x] at h
  · simpa only [liftJoin,slice] using h
  · intro a _ ha
    simp only [liftOther ha,mul_zero,sum_const_zero]
  · simp

end Ten.Reload
end

/-!
## The action on the remaining letters
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X : Type*}

theorem restIff {x y : I ↪ X} {g : Perm X} (h : act g x = y) (a : X) :
    g a ∈ (Set.range y)ᶜ ↔ a ∈ (Set.range x)ᶜ := by
  subst y
  simp only [Set.mem_compl_iff,Set.mem_range]
  exact not_congr (exists_congr fun _ => g.injective.eq_iff)

def restMap {x y : I ↪ X} (g : Perm X) (h : act g x = y) : Rest x ≃ Rest y where
  toFun a := ⟨g a,(restIff h _).mpr a.property⟩
  invFun b := ⟨g.symm b,(restIff h _).mp (by rw [g.apply_symm_apply];exact b.property)⟩
  left_inv a := Subtype.ext (g.symm_apply_apply _)
  right_inv b := Subtype.ext (g.apply_symm_apply _)

def moveRow {x y : I ↪ X} (g : Perm X) (h : act g x = y) :
    (J ↪ Rest x) ≃ (J ↪ Rest y) where
  toFun a := a.trans (restMap g h).toEmbedding
  invFun b := b.trans (restMap g h).symm.toEmbedding
  left_inv a := Function.Embedding.ext fun i => (restMap g h).symm_apply_apply (a i)
  right_inv b := Function.Embedding.ext fun i => (restMap g h).apply_symm_apply (b i)

theorem movedJoin {x y : I ↪ X} (g : Perm X) (h : act g x = y) (z : J ↪ Rest x) :
    act g (join x z) = join y (moveRow g h z) := by
  refine Function.Embedding.ext fun i => ?_
  cases i with
  | inl i => exact congrArg (fun e : I ↪ X => e i) h
  | inr => rfl

theorem backJoin {x y : I ↪ X} (g : Perm X) (h : act g x = y) (z : J ↪ Rest y) :
    act g.symm (join y z) = join x ((moveRow g h).symm z) := by
  apply (act g).injective
  rw [movedJoin g h,Equiv.apply_symm_apply]
  exact (act g).apply_symm_apply _

def extendRest (x : I ↪ X) (z : Perm (Rest x)) : Perm X :=
  Equiv.Perm.ofSubtype z

theorem extendResident (x : I ↪ X) (z : Perm (Rest x)) (i : I) :
    extendRest x z (x i) = x i :=
  Equiv.Perm.ofSubtype_apply_of_not_mem z (fun e => e (Set.mem_range_self i))

theorem extendOther (x : I ↪ X) (z : Perm (Rest x)) (a : Rest x) :
    extendRest x z a.val = (z a).val :=
  Equiv.Perm.ofSubtype_apply_of_mem z a.property

theorem extendFix (x : I ↪ X) (z : Perm (Rest x)) :
    act (extendRest x z) x = x := Function.Embedding.ext (extendResident x z)

theorem extendAct (x : I ↪ X) (z : Perm (Rest x)) (y : J ↪ Rest x) :
    act (extendRest x z) (join x y) = join x (act z y) := by
  refine Function.Embedding.ext fun i => ?_
  cases i with
  | inl i => exact extendResident x z i
  | inr i => exact extendOther x z (y i)

end Ten.Reload
end

/-!
## Two permutations agreeing on an ordered prefix

The equality of their images gives a permutation of the remaining
letters. Every fixed point of that permutation gives an agreement
of the original two permutations.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I J X : Type*}

abbrev place (x : I ↪ X) (h : Perm X) : I → X := fun i => h (x i)

def agree (a b : Perm X) {U : Type*} (L : U → X) := ∀ i, a (L i) = b (L i)

def turn (a b h : Perm X) := h⁻¹ * b⁻¹ * a * h

theorem turnIff (a b h : Perm X) (x y : X) :
    turn a b h x = y ↔ a (h x) = b (h y) := by
  change h.symm (b.symm (a (h x))) = y ↔ _
  rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq]

theorem fixPrefix (x : I ↪ X) {a b h : Perm X} (e : agree a b (place x h)) :
    act (turn a b h) x = x :=
  Function.Embedding.ext fun i => (turnIff a b h _ _).mpr (e i)

def induced (x : I ↪ X) {a b h : Perm X} (e : agree a b (place x h)) : Perm (Rest x) :=
  restMap _ (fixPrefix x e)

def plain {x : I ↪ X} (y : J ↪ Rest x) : J → X := fun i => (y i).val

theorem turnSuffix (x : I ↪ X) {a b h : Perm X} (e : agree a b (place x h))
    (r : Perm (Rest x)) (y z : J ↪ Rest x) :
    a ∘ ((h*extendRest x r) ∘ plain (x:=x) y) =
      b ∘ ((h*extendRest x r) ∘ plain (x:=x) z) ↔
      relabel r (induced x e) y = z := by
  rw [funext_iff,Function.Embedding.ext_iff]
  refine forall_congr' fun i => ?_
  change a (h (extendRest x r (y i).val)) = b (h (extendRest x r (z i).val)) ↔
    r.symm (induced x e (r (y i))) = z i
  rw [extendOther,extendOther,← turnIff,Equiv.symm_apply_eq]
  exact ⟨fun c => Subtype.ext c,fun c => congrArg Subtype.val c⟩

theorem stablePlace (x : I ↪ X) (h : Perm X) (r : Perm (Rest x)) :
    place x (h * extendRest x r) = place x h := by
  funext i
  exact congrArg h (extendResident _ _ _)

variable [Fintype I] [Fintype X]

def agreeCount (a b : Perm X) := (univ.filter fun u => a u = b u).card

theorem atStationary {w : Perm X} {i : X} (hi : i ∈ stationary w) : w i = i :=
  (mem_filter.mp hi).2

theorem fixBound (x : I ↪ X) {a b h : Perm X} (e : agree a b (place x h)) :
    (stationary (induced x e)).card ≤ agreeCount a b := by
  refine card_le_card_of_injOn (fun i : Rest x => h i.val) ?_
    ((h.injective.comp Subtype.val_injective).injOn)
  intro i hi
  have eq : induced x e i = i := atStationary hi
  exact mem_filter.mpr ⟨mem_univ _,(turnIff a b h _ _).mp (congrArg Subtype.val eq)⟩

end Ten.Reload
end

#print axioms Ten.Reload.separateE
#print axioms Ten.Reload.pureSlice
#print axioms Ten.Reload.movedJoin
#print axioms Ten.Reload.extendAct
#print axioms Ten.Reload.turnSuffix
#print axioms Ten.Reload.fixBound
