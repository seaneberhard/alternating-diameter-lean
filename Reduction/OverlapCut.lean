import Reduction.OverlapBase

/-! Within-block intersections are disjoint subsets of the full intersection. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap

variable {n p q : ℕ}

private lemma cut_left (P : Tuples n (p+q)) :
    labels (cut p q P).1 ⊆ labels P := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := mem_map.mp hz
  exact mem_map.mpr ⟨Fin.castAdd q i, mem_univ _, rfl⟩

private lemma cut_right (P : Tuples n (p+q)) :
    labels (cut p q P).2 ⊆ labels P := by
  intro z hz
  obtain ⟨j, _, rfl⟩ := mem_map.mp hz
  exact mem_map.mpr ⟨Fin.natAdd p j, mem_univ _, rfl⟩

private lemma cut_disjoint (P : Tuples n (p+q)) :
    Disjoint (labels (cut p q P).1) (labels (cut p q P).2) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨i, _, hi⟩ := mem_map.mp hz
  obtain ⟨j, _, hj⟩ := mem_map.mp hz'
  have e : P (Fin.castAdd q i) = P (Fin.natAdd p j) := hi.trans hj.symm
  have h := congrArg Fin.val (P.injective e)
  rw [Fin.val_castAdd, Fin.val_natAdd] at h
  omega

theorem hits_cut (P : Tuples n (p+q)) (v w : A n) :
    hits (cut p q P).1 v w + hits (cut p q P).2 v w ≤ hits P v w := by
  unfold hits
  have hd : Disjoint (labels (v⁻¹ • (cut p q P).1)) (labels (v⁻¹ • (cut p q P).2)) :=
    cut_disjoint (v⁻¹ • P)
  rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
  apply card_le_card
  exact union_subset (inter_subset_inter (cut_left (v⁻¹ • P)) (cut_left (w⁻¹ • P)))
    (inter_subset_inter (cut_right (v⁻¹ • P)) (cut_right (w⁻¹ • P)))

theorem wt_cut (P : Tuples n (p+q)) (v w : A n) :
    wt (cut p q P).1 (53/100) v w * wt (cut p q P).2 (53/100) v w ≤
      wt P (53/100) v w := by
  rcases Nat.eq_zero_or_pos n with h|hn
  · subst n
    have zero {a : ℕ} (Q : Tuples 0 a) : hits Q v w = 0 := by
      unfold hits
      exact Nat.eq_zero_of_le_zero (by simpa using
        (card_le_univ (labels (v⁻¹ • Q) ∩ labels (w⁻¹ • Q))))
    simp [wt, zero]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold wt
  rw [← rpow_add (zero_lt_one.trans_le h1), ← mul_add, ← Nat.cast_add]
  exact rpow_le_rpow_of_exponent_le h1
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hits_cut P v w)) (by norm_num))

end Babai.Alt.Overlap
end

