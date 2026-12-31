import Ten.TileFamilies

/-!
# Covering a finite set by cubes from one group

Bounds apply to all unions, with no disjointness requirement on the
family being counted. A disjoint tiling supplies the exact relation
between the number of cubes and the number of covered vertices.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {X : Type*} {S T : Finset X} {d k : ℕ}

def bundles (A : Finset (Finset X)) : ℕ → Finset (Finset X)
  | 0 => {∅}
  | k+1 => (bundles A k).biUnion fun S => A.image (S ∪ ·)

theorem bundlesCard (A : Finset (Finset X)) (k : ℕ) :
    (bundles A k).card ≤ A.card ^ k := by
  induction k with
  | zero => simp [bundles]
  | succ k ih =>
    rw [bundles,pow_succ]
    exact (card_biUnion_le_card_mul (bundles A k) (fun S => A.image (S ∪ ·)) A.card (fun _ _ => card_image_le)).trans
      (Nat.mul_le_mul_right _ ih)

theorem bundleAdd {A : Finset (Finset X)} (s : S ∈ bundles A k) (t : T ∈ A) :
    S ∪ T ∈ bundles A (k+1) := by
  rw [bundles]
  exact mem_biUnion.mpr ⟨_,s,mem_image_of_mem _ t⟩

variable {G : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {P : Subgroup G} {K : ℝ}

def covers (P : Subgroup G) (X : Type*) [Fintype X] [MulAction G X] (K : ℝ) (d k : ℕ) :=
  bundles (shapes P X K d) k

theorem coversCard (p : Ab2 P) (K : ℝ) (d k : ℕ) (hk : 0 ≤ K) :
    ((covers P X K d k).card:ℝ) ≤ ((Fintype.card X:ℝ)*K^d)^k := by
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg (shapes P X K d).card) (shapesCard (X:=X) p K d hk) k)
  exact_mod_cast bundlesCard (shapes P X K d) k

theorem coverTurn (s : S ∈ covers P X K d k) (a : G) :
    move a S ∈ covers (colour P a) X K d k := by
  unfold covers at *
  induction k generalizing S with
  | zero =>
    rw [bundles,mem_singleton] at s
    simp [s,move,bundles]
  | succ k ih =>
    rw [bundles] at s
    obtain ⟨T,hT,h⟩ := mem_biUnion.mp s
    obtain ⟨U,hU,rfl⟩ := mem_image.mp h
    rw [show move a (T ∪ U) = move a T ∪ move a U from image_union (f:=(a • ·)) T U]
    exact bundleAdd (ih hT) (shapeTurn hU a)

theorem undoCover {a : G} (s : S ∈ covers (colour P a) X K d k) :
    move a⁻¹ S ∈ covers P X K d k := by
  have q := coverTurn s a⁻¹
  rwa [undoColour] at q

end Ten.Three
end

#print axioms Ten.Three.coversCard
#print axioms Ten.Three.undoCover
