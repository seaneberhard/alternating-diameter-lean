import Thirteen.Short

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.XIII
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n : ℕ} {B : Finset (A n)} {x y : Fin n} {D : Finset (Fin n)}

/-- Before a ball stops acquiring images it gains at least one per step. -/
lemma escape_short (h : D.card < (orb (gen B) x).card) :
    ∃ u : gen B, u.val ∈ ball B D.card ∧ u.val.val x ∉ D := by
  let R := reachable (mark B) x D.card
  have out : ¬ R ⊆ D := by
    intro sub
    apply h.not_ge
    apply card_le_card
    intro z hz
    obtain ⟨g,rfl⟩ := mem_orb.mp hz
    apply sub
    by_contra miss
    exact (missing_grows (mark_top B) miss D.card le_rfl).not_ge (card_le_card sub)
  obtain ⟨z,hz,hzD⟩ := Finset.not_subset.mp out
  obtain ⟨u,hu,rfl⟩ := mem_reachable.mp hz
  refine ⟨u,?_,hzD⟩
  have short : (gen B).subtype u ∈ ball B (1 * (D.card : ℝ)) :=
    Vtlean.NonVN.transport (gen B).subtype zero_le_one (Nat.cast_nonneg _)
      (fun _ hb => subset_ball le_rfl (mem_filter.mp hb).2) hu
  rw [one_mul] at short
  exact short

/-- Choose a correction for each possible second image in D. The first
image must avoid D and its inverse images under all these corrections. -/
lemma avoid_short (hx : x ∈ bigPart B) (hy : y ∈ bigPart B) (hD : D.card ≤ 5000) :
    ∃ u ∈ ball B (10^9), u.val x ∉ D ∧ u.val y ∉ D := by
  have bigx : 10^8 < (orb (gen B) x).card := (mem_filter.mp hx).2
  have bigy : 10^8 < (orb (gen B) y).card := (mem_filter.mp hy).2
  have correct (z : Fin n) :
      ∃ v ∈ ball B D.card, z ∈ orb (gen B) y → v.val z ∉ D := by
    by_cases hz : z ∈ orb (gen B) y
    · obtain ⟨v,hv,ev⟩ := escape_short (B:=B) (D:=D) (x:=z)
        (by rw [orb_shift hz]; omega)
      exact ⟨v.val,hv,fun _ => ev⟩
    exact ⟨1,one_ball _ _,fun h => (hz h).elim⟩
  choose v hv ev using correct
  let F : Fin n × Fin n → Fin n := fun p => (v p.1).val.symm p.2
  let T := D ∪ (D ×ˢ D).image F
  have cap : T.card ≤ 5000 + 5000 * 5000 := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add hD
    apply card_image_le.trans
    rw [card_product]
    exact Nat.mul_le_mul hD hD
  obtain ⟨u,hu,eu⟩ := escape_short (B:=B) (D:=T) (x:=x) (by omega)
  have len : (D.card : ℝ) + T.card ≤ 10^9 := by
    exact_mod_cast (show D.card + T.card ≤ 10^9 by omega)
  by_cases hit : u.val.val y ∈ D
  · let z := u.val.val y
    have hz : z ∈ orb (gen B) y := in_orb u y
    refine ⟨v z * u.val,ball_mono len
      (mem_ball_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hv z) hu),?_,ev z hz⟩
    intro bad
    change (v z).val (u.val.val x) ∈ D at bad
    apply eu
    apply mem_union_right
    exact mem_image.mpr ⟨(z,(v z).val (u.val.val x)),mem_product.mpr ⟨hit,bad⟩,
      (v z).val.symm_apply_apply _⟩
  exact ⟨u.val,ball_mono ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans len) hu,
    fun h => eu (mem_union_left _ h),hit⟩

end Diameter250.XIII
