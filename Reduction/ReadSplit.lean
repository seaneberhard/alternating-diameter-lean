import Reduction.ReadPositive
import Reduction.ReadBlock
import Mathlib.Data.Fintype.Powerset

/-! The two within-block overlaps are functions of a single set of matches. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading

open Direct
variable {n h p : ℕ}

private def blockCount (e : Fin h ↪ Fin p) (I : Finset (Fin p)) : ℕ :=
  (univ.filter fun a => e a ∈ I).card

private lemma blockCount_le (e : Fin h ↪ Fin p) (I : Finset (Fin p)) :
    blockCount e I ≤ h := by
  simpa only [blockCount, Fintype.card_fin] using card_le_univ (univ.filter fun a => e a ∈ I)

private lemma blockCount_meets (P : Tuples n p) (D : Fin p → Finset (Fin n))
    (e : Fin h ↪ Fin p) (v w : A n)
    (same : ∀ a, D (e a) = Overlap.labels (w⁻¹ • face e P)) :
    blockCount e (meets P D v) = Overlap.hits (face e P) v w := by
  let U := univ.filter fun a => e a ∈ meets P D v
  have mem (a : Fin h) : a ∈ U ↔ (v⁻¹ • face e P) a ∈ Overlap.labels (w⁻¹ • face e P) := by
    rw [← same a]
    simp only [U, meets, mem_filter, mem_univ, true_and]
    rfl
  have eq : U.map (v⁻¹ • face e P) =
      Overlap.labels (v⁻¹ • face e P) ∩ Overlap.labels (w⁻¹ • face e P) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨mem_map.mpr ⟨a, mem_univ _, rfl⟩, (mem a).mp ha⟩
    · intro hz
      obtain ⟨left, right⟩ := mem_inter.mp hz
      obtain ⟨a, _, rfl⟩ := mem_map.mp left
      exact mem_map.mpr ⟨a, (mem a).mpr right, rfl⟩
  rw [Overlap.hits, ← eq, card_map]
  rfl

/-- Index the coefficients by marked positions back in the original prefix. -/
private lemma blockPositive {f : ℕ} (e : Fin h ↪ Fin p) (hf : f ≤ n) (hp : 2*h ≤ n) :
    Positive (fun I => blockK n f h (blockCount e I)) := by
  obtain ⟨c,hc,expand⟩ := block_expansion hf hp
  refine ⟨Finset (Fin h),inferInstance,fun A => c A.card,fun A => A.map e,
    fun A => hc _,?_⟩
  intro I
  let S := univ.filter fun a => e a ∈ I
  change blockK n f h S.card = ∑ A : Finset (Fin h), if A.map e ⊆ I then c A.card else 0
  rw [expand S, ← sum_filter]
  refine congrArg (fun U : Finset (Finset (Fin h)) => ∑ A ∈ U, c A.card) ?_
  ext A
  simp only [mem_powerset,mem_filter,mem_univ,true_and]
  constructor
  · intro ha z hz
    obtain ⟨a,he,rfl⟩ := mem_map.mp hz
    exact (mem_filter.mp (ha he)).2
  · intro ha a he
    exact mem_filter.mpr ⟨mem_univ _,ha (mem_map.mpr ⟨a,he,rfl⟩)⟩

/-- Independent blocks multiply the coefficients and unite the requests. -/
private lemma jointPositive {K L : Finset (Fin p) → ℝ} (hk : Positive K) (hl : Positive L) :
    Positive (fun I => K I * L I) := by
  obtain ⟨T,instT,c,A,hc,eq₁⟩ := hk
  obtain ⟨U,instU,d,B,hd,eq₂⟩ := hl
  refine ⟨T × U,inferInstance,fun t => c t.1 * d t.2,fun t => A t.1 ∪ B t.2,
    fun t => mul_nonneg (hc t.1) (hd t.2),?_⟩
  intro I
  simp only [eq₁ I,eq₂ I,Fintype.sum_prod_type]
  rw [sum_mul]
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  by_cases h : A t ⊆ I <;> by_cases h' : B u ⊆ I <;> simp [union_subset_iff,h,h']

/-- Matches are tested only against the corresponding block of the other
inverse prefix. Cross-block coincidences do not affect either count. -/
theorem split_meets_positive {f : ℕ} (i j : ℕ) (P : Tuples n (i+j)) (w : A n)
    (hf : f ≤ n) (hp : 2*(i+j) ≤ n) :
    ∃ (D : Fin (i+j) → Finset (Fin n)) (m₁ m₂ : Finset (Fin (i+j)) → ℕ),
      (∀ a, D a ⊆ Overlap.labels (w⁻¹ • P)) ∧
      (∀ I, m₁ I ≤ i ∧ m₂ I ≤ j) ∧
      Positive (fun I => blockK n f i (m₁ I) * blockK n f j (m₂ I)) ∧
      ∀ v : A n, m₁ (meets P D v) = Overlap.hits (cut i j P).1 v w ∧
        m₂ (meets P D v) = Overlap.hits (cut i j P).2 v w := by
  let D := fun a : Fin (i+j) =>
    if a.val < i then Overlap.labels (w⁻¹ • (cut i j P).1) else Overlap.labels (w⁻¹ • (cut i j P).2)
  refine ⟨D, blockCount (Fin.castAddEmb j), blockCount (Fin.natAddEmb i), ?_,
    fun I => ⟨blockCount_le _ I, blockCount_le _ I⟩, ?_, ?_⟩
  · intro a z hz
    unfold D at hz
    split at hz
    · obtain ⟨b, _, rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨Fin.castAdd j b, mem_univ _, rfl⟩
    · obtain ⟨b, _, rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨Fin.natAdd i b, mem_univ _, rfl⟩
  · exact jointPositive (blockPositive (Fin.castAddEmb j) hf (by omega))
      (blockPositive (Fin.natAddEmb i) hf (by omega))
  · intro v
    refine ⟨blockCount_meets P D (Fin.castAddEmb j) v w ?_,
      blockCount_meets P D (Fin.natAddEmb i) v w ?_⟩
    · intro a
      exact ite_eq_left (show (Fin.castAdd j a).val < i from a.isLt)
    · intro a
      exact ite_eq_right (show ¬ (Fin.natAdd i a).val < i by rw [Fin.val_natAdd]; omega)

end Babai.Alt.Reading
end
