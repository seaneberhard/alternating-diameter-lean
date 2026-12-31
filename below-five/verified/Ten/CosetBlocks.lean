import Ten.ManyBlocks

/-!
# Packing the orbits by blocks of a common size

Grow a maximal domain carrying the required block property. Fewer
than B letters can remain in each orbit, since otherwise one more
block could be added.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three


variable {X G : Type*} [Group G] [MulAction G X] {B : ℕ}
    {A : Blocks X B} {Y : Finset X} {C : Finset G}

def void (X : Type*) (B : ℕ) : Blocks X B where
  domain := ∅
  part _ := ∅
  belongs := by simp
  inside := by simp
  size := by simp
  same := by simp

theorem voidRigid (C : Finset G) (B : ℕ) : Rigid (void X B) C := by
  intro g hg h hh x hx
  simp [void] at hx

def addBlock (A : Blocks X B) (Y : Finset X)
    (sz : Y.card = B) (away : Disjoint Y A.domain) : Blocks X B where
  domain := Y ∪ A.domain
  part x := if x ∈ Y then Y else A.part x
  belongs := by
    intro x hx
    split
    · assumption
    · rename_i off
      exact A.belongs _ ((mem_union.mp hx).resolve_left off)
  inside := by
    intro x hx
    split
    · exact subset_union_left
    · rename_i off
      exact (A.inside _ ((mem_union.mp hx).resolve_left off)).trans subset_union_right
  size := by
    intro x hx
    split
    · exact sz
    · rename_i off
      exact A.size _ ((mem_union.mp hx).resolve_left off)
  same := by
    intro x hx y hy
    by_cases h : x ∈ Y
    · rw [ite_eq_left h] at hy
      rw [ite_eq_left h,ite_eq_left hy]
    rw [ite_eq_right h] at hy
    have q := (mem_union.mp hx).resolve_left h
    have b : y ∉ Y := fun f => disjoint_left.mp away f (A.inside _ q hy)
    rw [ite_eq_right h,ite_eq_right b]
    exact A.same x q y hy

theorem addRigid (p : Rigid A C) (sz : Y.card = B) (away : Disjoint Y A.domain)
    (ok : ∀ g ∈ C, ∀ h ∈ C, ∀ x ∈ Y, g • x = h • x → equalAt g h Y) :
    Rigid (addBlock A Y sz away) C := by
  intro g hg h hh x hx eq
  change x ∈ Y ∪ A.domain at hx
  change equalAt g h (if x ∈ Y then Y else A.part x)
  split
  · exact ok _ hg _ hh _ (by assumption) eq
  · rename_i off
    exact p _ hg _ hh _ ((mem_union.mp hx).resolve_left off) eq

variable [Fintype X]

theorem largestRigid (C : Finset G) (X : Type*) [Fintype X] [MulAction G X] (B : ℕ) :
    ∃ A : Blocks X B, Rigid A C ∧
      ∀ D : Blocks X B, Rigid D C → D.domain.card ≤ A.domain.card := by
  let good := (univ : Finset (Finset X)).filter fun U =>
    ∃ A : Blocks X B, Rigid A C ∧ A.domain = U
  have ne : good.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,void X B,voidRigid C B,rfl⟩⟩
  obtain ⟨U,hU,top⟩ := exists_max_image good Finset.card ne
  obtain ⟨A,p,rfl⟩ := (mem_filter.mp hU).2
  exact ⟨A,p,fun D r => top _ (mem_filter.mpr ⟨mem_univ _,D,r,rfl⟩)⟩

omit [Fintype X] in
theorem remainder (p : Rigid A C) (hb : 0 < B)
    (top : ∀ D : Blocks X B, Rigid D C → D.domain.card ≤ A.domain.card)
    (S : Finset X) (ok : ∀ g ∈ C, ∀ h ∈ C, ∀ x ∈ S, g • x = h • x → equalAt g h S) :
    (S \ A.domain).card < B := by
  by_contra! le
  obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq le
  have dis : Disjoint Y A.domain := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (sub hx)).2
  have f : Y ⊆ S := sub.trans sdiff_subset
  have b := top _ (addRigid p sz dis fun g hg h hh x hx eq y hy =>
    ok g hg h hh x (f hx) eq y (f hy))
  change (Y ∪ A.domain).card ≤ A.domain.card at b
  rw [card_union_of_disjoint dis,sz] at b
  omega


end Ten.Markers
end

/-!
## Keeping at least half of the letters in long orbits
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three


variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    {P : Subgroup G} {B : ℕ} {C : Finset G}

theorem patchEq {x y : X} (e : y ∈ patch P x) : patch P y = patch P x := by
  obtain ⟨a,ha,rfl⟩ := memPatch.mp e
  ext z
  constructor
  · intro hz
    obtain ⟨g,hg,rfl⟩ := memPatch.mp hz
    exact memPatch.mpr ⟨g*a,P.mul_mem hg ha,mul_smul _ _ _⟩
  intro hz
  obtain ⟨g,hg,rfl⟩ := memPatch.mp hz
  exact memPatch.mpr ⟨g*a⁻¹,P.mul_mem hg (P.inv_mem ha),by rw [mul_smul,inv_smul_smul]⟩

theorem patchDisjoint (P : Subgroup G) (T : Finset X)
    {S V : Finset X} (u : S ∈ T.image (patch P)) (v : V ∈ T.image (patch P))
    (ne : S ≠ V) : Disjoint S V := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp u
  obtain ⟨y,_,rfl⟩ := mem_image.mp v
  exact disjoint_left.mpr fun _ a b => ne ((patchEq a).symm.trans (patchEq b))

theorem coverClasses (P : Subgroup G) (T W : Finset X)
    (cover : ∀ x ∈ T, (patch P x).card ≤ 2*((patch P x) ∩ W).card) :
    T.card ≤ 2*W.card := by
  let U := T.image (patch P)
  have sub : T ⊆ U.biUnion id := fun x hx =>
    mem_biUnion.mpr ⟨patch P x,mem_image_of_mem _ hx,patchSelf P x⟩
  have pair : Set.PairwiseDisjoint (↑U : Set (Finset X)) (fun S => S ∩ W) := by
    intro S u V v ne
    exact (patchDisjoint P T u v ne).mono inter_subset_left inter_subset_left
  have b : U.biUnion (fun S => S ∩ W) ⊆ W := by
    intro x hx
    obtain ⟨S,_,h⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp h).2
  have small := card_le_card b
  rw [card_biUnion pair] at small
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 small)
  rw [mul_sum]
  apply sum_le_sum
  intro S hS
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
  exact cover x hx

def Locked (P : Subgroup G) (C : Finset G) (X : Type*) [MulAction G X] :=
  ∀ g ∈ C, ∀ h ∈ C, ∀ x : X, g • x = h • x → equalAt g h (patch P x)

variable [Fintype X]

theorem paving (hb : 0 < B) (lock : Locked P C X) (T : Finset X)
    (large : ∀ x ∈ T, 2*B ≤ (patch P x).card) :
    ∃ A : Blocks X B, Rigid A C ∧ T.card ≤ 2*A.domain.card := by
  obtain ⟨A,p,top⟩ := largestRigid C X B
  refine ⟨A,p,coverClasses P T A.domain ?_⟩
  intro x hx
  have t := remainder p hb top (patch P x) (by
    intro g hg h hh y hy eq
    have s := lock g hg h hh y eq
    rwa [patchEq hy] at s)
  have u := card_sdiff_add_card_inter (patch P x) A.domain
  have b := large _ hx
  omega


end Ten.Markers
end

/-!
## Blocks from a coset of a centralizer

The group producing the orbits and the group producing the coset
are allowed to be different. This covers a coset of an abelian
group and a coset of the centralizer of a single permutation.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

open Ten.Centres Ten.Involution

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    {P J : Subgroup G} {T : Finset G} {L : ℝ}

def Centralizes (J P : Subgroup G) := ∀ u ∈ J, ∀ v ∈ P, Commute u v

omit [Fintype G] in
theorem cyclicCase (g : G) : Centralizes (central g) (Subgroup.zpowers g) := by
  intro u hu v hv
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  exact (Subgroup.mem_centralizer_singleton_iff.mp hu).zpow_right k

theorem lockedCoset (x : G) (U : Finset G) (sub : ∀ u ∈ U, u ∈ J)
    (cm : Centralizes J P) :
    Locked P (U.image (x*·)) X := by
  intro g hg h hh z eq y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hh
  obtain ⟨v,hv,rfl⟩ := memPatch.mp hy
  rw [mul_smul,mul_smul] at eq
  have e := (MulAction.injective x) eq
  rw [mul_smul,mul_smul,← mul_smul a v,(cm _ (sub _ ha) _ hv).eq,mul_smul,e,
    ← mul_smul b v,(cm _ (sub _ hb) _ hv).eq,mul_smul]

theorem onCoset (X : Type*) [MulAction G X] (t : Thick T J L) (cm : Centralizes J P) :
    ∃ C ⊆ T, L < C.card ∧ Locked P C X := by
  obtain ⟨x,U,sz,sub⟩ := t
  refine ⟨U.image (x*·),?_,?_,lockedCoset x U (fun i h => (sub i h).1) cm⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    exact (sub u hu).2
  rwa [card_image_of_injective _ (mul_right_injective x)]

variable [Fintype X]

omit [Fintype G] in
theorem separate {d : Law.Gauge G} {H : ℝ} {q : ℕ} {C : Finset G}
    (near : ∀ g ∈ C, d.dist g ≤ H)
    (off : ∀ a, d.dist a ≤ 2*H → a ≠ 1 → fixedCount X a < q) :
    ∀ g ∈ C, ∀ h ∈ C, g ≠ h → (agreeSet (X:=X) g h).card < q := by
  intro g hg h hh e
  have a : d.dist (g⁻¹*h) ≤ 2*H := by
    refine (d.triangle _ _).trans ?_
    rw [d.rev]
    linarith only [near g hg,near h hh]
  apply lt_of_le_of_lt _ (off _ a (fun t => e (inv_mul_eq_one.mp t)))
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (Ten.Involution.eq_iff g h x).mp (mem_filter.mp hx).2.symm⟩


end Ten.Markers
end

#print axioms Ten.Markers.largestRigid
#print axioms Ten.Markers.remainder
#print axioms Ten.Markers.paving
#print axioms Ten.Markers.cyclicCase
#print axioms Ten.Markers.onCoset
#print axioms Ten.Markers.separate
