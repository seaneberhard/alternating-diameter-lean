import Ten.PatternRows

/-!
# Erasing coincidences with a fixed tuple

When the two tuples have the same letters, pair them with fresh letters.
When one letter is already outside, the corresponding toggle does not
change the pattern. Thus every erased-pattern function is flat on the
Boolean lattice, which forces a harmonic flat function to vanish.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Harmonic

variable {I X : Type*} (y : I ↪ X) (f : Row I X)

def lookup (P : I → I → Prop) : ℝ :=
  if h : ∃ z, pattern y z ∅ = P then f h.choose else 0

def masked (S : Finset I) : Row I X := fun x => lookup y f (pattern y x S)

theorem recover (h : Depends y f) (x : I ↪ X) :
    lookup y f (pattern y x ∅) = f x := by
  have e : ∃ z, pattern y z ∅ = pattern y x ∅ := ⟨x,rfl⟩
  rw [lookup,dite_eq_left e]
  exact h _ _ e.choose_spec

theorem masked_ignores (S : Finset I) (i : I) (hi : i ∈ S) : Ignores i (masked y f S) := by
  intro x z h
  apply congrArg (lookup y f)
  funext a b
  by_cases e : a = i
  · subst a
    simp [pattern,hi]
  · simp only [pattern,h a e]

theorem erased (hd : Depends y f) (x z : I ↪ X)
    (fresh : ∀ i j, z i ≠ y j) (S : Finset I)
    (u : I ↪ X) (hu : ∀ i, u i = if i ∈ S then z i else x i) :
    masked y f S x = f u := by
  have he : pattern y x S = pattern y u ∅ := by
    funext i j
    by_cases hi : i ∈ S <;> simp [pattern,hu,hi,fresh]
  rw [masked,he,recover y f hd]

theorem mix (x z : I ↪ X) (hz : ∀ i j, z i ≠ x j) :
    ∃ v : Finset I → I ↪ X, Cube v ∧ ∀ S i, v S i = if i ∈ S then z i else x i := by
  let v (S : Finset I) : I ↪ X := ⟨fun i => if i ∈ S then z i else x i,by
    intro i j h
    dsimp only at h
    split at h <;> split at h
    · exact z.injective h
    · exact False.elim (hz i j h)
    · exact False.elim (hz j i h.symm)
    · exact x.injective h⟩
  refine ⟨v,fun S T i h => ?_,fun _ _ => rfl⟩
  change (if i ∈ S then z i else x i) = (if i ∈ T then z i else x i)
  simp only [h]

variable [Fintype I] [Fintype X] (large : 2 * Fintype.card I ≤ Fintype.card X)
include large

theorem outside : ∃ z : I ↪ X, ∀ i j, z i ≠ y j := by
  have eq : Fintype.card {x // x ∈ Set.range y} = Fintype.card I :=
    Fintype.card_congr (Equiv.ofInjective y y.injective).symm
  have h : Fintype.card I ≤ Fintype.card {x // x ∉ Set.range y} := by
    rw [Fintype.card_subtype_compl,eq]
    omega
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨⟨fun i => (z i).val,fun _ _ e => z.injective (Subtype.ext e)⟩,
    fun i j e => (z i).property ⟨j,e.symm⟩⟩

theorem mask_alt (hd : Depends y f) (hf : Flat f) (x : I ↪ X) :
    alt (fun S => masked y f S x) = 0 := by
  by_cases h : ∀ i, ∃ j, x i = y j
  · obtain ⟨z,hz⟩ := outside y large
    have dis (i j : I) : z i ≠ x j := by
      obtain ⟨k,e⟩ := h j
      rw [e]
      exact hz i k
    obtain ⟨v,hv,ev⟩ := mix x z dis
    have e (S : Finset I) : masked y f S x = f (v S) := erased y f hd x z hz S _ (ev S)
    simp only [e]
    exact hf _ hv
  · simp only [not_forall, not_exists] at h
    obtain ⟨i,hi⟩ := h
    refine cancel i _ fun S _ => congrArg (lookup y f) ?_
    funext a b
    by_cases e : a = i
    · subst a; simp [pattern,hi]
    · simp [pattern,e]

theorem at_reference (hp : Pure f) (hf : Flat f) : f y = 0 := by
  let g := symm y f
  have hg : Pure g := symm_pure y hp
  have hf' : Flat g := symm_flat y hf
  have hd : Depends y g := symm_depends _ _
  have zero : g = 0 := hg.zero_test (masked y g)
    (funext (recover y g hd)) (masked_ignores y g) (mask_alt y g large hd hf')
  have e : symm y f y = 0 := congrFun zero y
  rw [symm_value] at e
  exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem zero_of_flat (hp : Pure f) (hf : Flat f) : f = 0 :=
  funext fun x => at_reference x f large hp hf

end Ten.Harmonic

#print axioms Ten.Harmonic.zero_of_flat
