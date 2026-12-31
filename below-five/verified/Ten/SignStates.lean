import Ten.Escape
import Mathlib.Logic.Equiv.Basic

/-!
# Alternating phases of the sign walk

At each step apply a unit power of the permutation of the current phase,
then switch phase. A set closed under both sign choices projects to a set
invariant under both permutations. The proof uses only finiteness of the
closed set. Combined with erosion this gives the bound in Lemma 5.4.
-/
open Finset
open scoped Classical
noncomputable section
namespace Ten.Escape

variable {X : Type*} {K : ℕ} (A : Bool → Equiv.Perm X)

def trans (s : X × Bool) (b : Bool) : X × Bool :=
  (if b then A s.2 s.1 else (A s.2).symm s.1, !s.2)

theorem inj (b : Bool) : Function.Injective (fun s => trans A s b) := by
  rintro ⟨x,c⟩ ⟨y,d⟩ h
  have e : c = d := by simpa [trans] using congrArg Prod.snd h
  subst d
  cases b
  · have h' : x = y := (A c).symm.injective (congrArg Prod.fst h)
    rw [h']
  · have h' : x = y := (A c).injective (congrArg Prod.fst h)
    rw [h']

theorem invariant (S : Finset (X × Bool))
    (closed : ∀ s ∈ S, ∀ b, trans A s b ∈ S) :
    ∀ x ∈ S.image Prod.fst, ∀ c, A c x ∈ S.image Prod.fst := by
  have back : S.image (fun s => trans A s false) = S := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨s,h,rfl⟩ := mem_image.mp hy
      exact closed s h false
    · rw [card_image_of_injective _ (inj A false)]
  intro x hx c
  obtain ⟨⟨y,d⟩,h,rfl⟩ := mem_image.mp hx
  by_cases e : d = c
  · subst d
    exact mem_image.mpr ⟨_,closed _ h true,rfl⟩
  · obtain ⟨⟨z,b⟩,hz,hstep⟩ := mem_image.mp (back.symm ▸ h :
        (y,d) ∈ S.image (fun s => trans A s false))
    have eb : b = c := by
      have a : (!b) = d := congrArg Prod.snd hstep
      cases b <;> cases c <;> cases d <;> simp_all
    subst b
    have h₁ : (A c).symm z = y := congrArg Prod.fst hstep
    exact mem_image.mpr ⟨(z,c),hz,by simp [← h₁]⟩

def alternating (ok : X × Bool → Bool → Prop) : Trial (X × Bool) :=
  ⟨trans A,ok⟩

/-- Work inside one orbit of size larger than K, or on the union of such
orbits. Any nonempty invariant set there has cardinality larger than K. -/
theorem signs (ok : X × Bool → Bool → Prop) (B : Finset (X × Bool))
    (both : ∀ s, ok s false → ok s true → s ∈ B) (small : B.card ≤ K)
    (large : ∀ U : Finset X, (∀ x ∈ U, ∀ c, A c x ∈ U) → U.Nonempty → K < U.card)
    (r : ℕ) (s : X × Bool) :
    count (alternating A ok) (fun _ => 1) ((K+1)*r) s ≤ (2^(K+1)-1)^r := by
  apply blocks _ B both small _ r s
  intro S sub closed
  by_contra ne
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ne
  have bad := large _ (invariant A S closed) ⟨_,mem_image_of_mem Prod.fst hx⟩
  exact bad.not_ge (card_image_le.trans ((card_le_card sub).trans small))

end Ten.Escape
end
#print axioms Ten.Escape.invariant
#print axioms Ten.Escape.signs
