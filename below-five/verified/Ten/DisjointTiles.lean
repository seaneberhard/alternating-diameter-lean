import Ten.TileCovers

/-!
# Removing a single tile at a time

A set stable under a fixed-point-free involution is tiled by edges.
For two commuting involutions with no fixed points of either one or
of their product, the corresponding tiles have four points.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {X : Type*} {S T : Finset X}

theorem tileInduction {A : Finset (Finset X)} {L : ℕ} (hl : 0 < L)
    (B : Finset X → Prop)
    (step : ∀ U, B U → U.Nonempty → ∃ V ∈ A, V ⊆ U ∧ V.card = L ∧ B (U \ V))
    (s : B S) : ∃ k, S ∈ bundles A k ∧ S.card = L*k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · subst S
      exact ⟨0,by simp [bundles],by simp⟩
    obtain ⟨T,t,sub,hT,bs⟩ := step S s ne
    have sz := card_sdiff_add_card_eq_card sub
    have ss : S \ T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset,fun e => by rw [e] at sz;omega⟩
    obtain ⟨k,m,eq⟩ := ih _ ss bs
    refine ⟨k+1,?_,?_⟩
    · have e := bundleAdd m t
      rwa [sdiff_union_of_subset sub] at e
    rw [Nat.mul_succ]
    omega

variable {G : Type*} [Group G] [MulAction G X] {a b : G} {x : X}

theorem Stable.removeTile (s : Stable a S) (t : Stable a T) (ha : a*a=1) :
    Stable a (S \ T) := by
  intro y hy
  obtain ⟨sy,ty⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨s _ sy,fun f => ty ?_⟩
  have h := t _ f
  rwa [← mul_smul,ha,one_smul] at h

theorem Stable.enlargedSubset (s : Stable a S) (t : T ⊆ S) : enlarge a T ⊆ S := by
  apply union_subset t
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact s _ (t hz)

theorem edgeCard (h : a • x ≠ x) : (enlarge a {x}).card = 2 := by
  simp [enlarge,Ne.symm h]

theorem squareCard (ab : Commute a b) (hb : b*b=1) (ha : a • x ≠ x) (h : b • x ≠ x)
    (e : (a⁻¹*b) • x ≠ x) : (enlarge b (enlarge a {x})).card = 4 := by
  have diff : b • x ≠ a • x := fun t => e (by rw [mul_smul,t,inv_smul_smul])
  have f : b • (a • x) ≠ x := by
    intro t
    have h' := congrArg (b • ·) t
    rw [← mul_smul,hb,one_smul] at h'
    exact diff h'.symm
  have m : b • (a • x) ≠ a • x := by
    rw [← mul_smul,ab.symm.eq,mul_smul]
    exact fun t => h (MulAction.injective a t)
  have d : Disjoint (enlarge a {x}) (move b (enlarge a {x})) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨v,hm,rfl⟩ := mem_image.mp hv
    simp only [enlarge,image_singleton,mem_union,mem_singleton] at hu hm
    rcases hm with rfl|rfl
    · exact hu.elim h diff
    · exact hu.elim f m
  change (enlarge a {x} ∪ move b (enlarge a {x})).card = 4
  rw [card_union_of_disjoint d,moveCard,edgeCard ha]

variable [Fintype G] [Fintype X] {P : Subgroup G} {K : ℝ}

omit [Fintype G] in
theorem Ab2.mul (p : Ab2 P) (ha : a ∈ P) : a*a=1 := by rw [← pow_two,p.sq _ ha]

theorem edgeCover (p : Ab2 P) (ha : a ∈ P) (s : Stable a S)
    (good : ∀ x ∈ S, ((patch P x).card:ℝ) ≤ K ∧ a • x ≠ x) :
    ∃ k, S ∈ covers P X K 1 k ∧ S.card = 2*k := by
  let B (U : Finset X) := U ⊆ S ∧ Stable a U
  refine tileInduction (A:=shapes P X K 1) (by norm_num) B ?_ ⟨Subset.rfl,s⟩
  intro U hU ne
  obtain ⟨x,hx⟩ := ne
  have q := good x (hU.1 hx)
  have t : ({x} : Finset X) ∈ tiles P x 0 := by simp [tiles]
  exact ⟨_,memShapes.mpr ⟨x,q.1,tilesStep t ha⟩,
    hU.2.enlargedSubset (singleton_subset_iff.mpr hx),edgeCard q.2,
    sdiff_subset.trans hU.1,hU.2.removeTile (Stable.enlarge_self (p.mul ha) _) (p.mul ha)⟩

theorem squareCover (p : Ab2 P) (ha : a ∈ P) (hb : b ∈ P)
    (s : Stable a S) (t : Stable b S)
    (good : ∀ x ∈ S, ((patch P x).card:ℝ) ≤ K ∧
      a • x ≠ x ∧ b • x ≠ x ∧ (a⁻¹*b) • x ≠ x) :
    ∃ k, S ∈ covers P X K 2 k ∧ S.card = 4*k := by
  let B (U : Finset X) := U ⊆ S ∧ Stable a U ∧ Stable b U
  refine tileInduction (A:=shapes P X K 2) (by norm_num) B ?_ ⟨Subset.rfl,s,t⟩
  intro U hU ne
  obtain ⟨x,hx⟩ := ne
  obtain ⟨size,na,nb,nab⟩ := good x (hU.1 hx)
  have cm := p.cm _ ha _ hb
  have base : ({x} : Finset X) ∈ tiles P x 0 := by simp [tiles]
  exact ⟨_,memShapes.mpr ⟨x,size,tilesStep (tilesStep base ha) hb⟩,
    hU.2.2.enlargedSubset (hU.2.1.enlargedSubset (singleton_subset_iff.mpr hx)),
    squareCard cm (p.mul hb) na nb nab,sdiff_subset.trans hU.1,
    hU.2.1.removeTile ((Stable.enlarge_self (p.mul ha) _).extend cm) (p.mul ha),
    hU.2.2.removeTile (Stable.enlarge_self (p.mul hb) _) (p.mul hb)⟩

end Ten.Three
end

#print axioms Ten.Three.edgeCover
#print axioms Ten.Three.squareCover
