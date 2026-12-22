import Reduction.OverlapBase

/-! Two membership tests cost one pin per distinct label in the union. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p k : ℕ} {B : Finset (A n)} {μ : Law B}

private lemma pin_cover (F : Finset (Fin n)) (P : Tuples n p) (V : A n)
    (h : pin P F V) (x : Fin n) (hx : x ∈ labels P) :
    (V⁻¹).val x ∈ F := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  exact h i

private lemma union_price (hn : 1 ≤ (n:ℝ)) (F : Finset (Fin n))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (P : Tuples n p) (v w : A n)
    {m : ℕ} (size : m + hits P v w = p * 2) :
    chargePins n F.card m ≤ (chargePins n F.card p)^2 * wt P (53/100) v w := by
  have pos := zero_lt_one.trans_le hn
  let a := 2*(F.card:ℝ)/n
  have ha : 1 ≤ a * (n:ℝ)^(53/100:ℝ) := by
    unfold a
    rw [div_mul_eq_mul_div,le_div_iff₀ pos,one_mul]
    have bound := mul_le_mul_of_nonneg_right hf
      (by positivity : 0 ≤ (n:ℝ)^(53/100:ℝ))
    rw [← Real.rpow_add pos,show (47/100:ℝ)+53/100 = 1 by norm_num,
      Real.rpow_one] at bound
    linarith only [pos, bound]
  have h := le_mul_of_one_le_right
    (by unfold a; positivity : 0 ≤ a^m) (one_le_pow₀ (n:=hits P v w) ha)
  rw [mul_pow,← mul_assoc,← pow_add,size,pow_mul] at h
  unfold wt
  rw [Real.rpow_mul_natCast pos.le]
  exact h

theorem pin_twice (hk : k+2 ≤ n) (large : 2*k ≤ n) (len : 2*p ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k)) (F : Finset (Fin n))
    (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card) (P : Tuples n p) (v w : A n) :
    μ.prob (fun V => pin P (movedSet V F) v ∧ pin P (movedSet V F) w) ≤
      2 * (chargePins n F.card p)^2 * wt P (53/100) v w := by
  let U := labels (v⁻¹ • P) ∪ labels (w⁻¹ • P)
  let T : Tuples n U.card := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have size : U.card + hits P v w = p * 2 := by
    unfold U hits
    rw [card_union_add_card_inter]
    simp [labels, mul_two]
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have he : precision n k ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one)
  rw [mul_assoc]
  refine (μ.prob_mono (Q:=pin T F) ?_).trans
    ((pin_upper (by omega) (by omega) T F (marginal hm hk (by omega)) he).trans
      (mul_le_mul_of_nonneg_left (union_price one F hf P v w size) (by norm_num)))
  intro V _ e i
  have hi : T i ∈ U := (U.equivFin.symm i).property
  rcases mem_union.mp hi with h|h
  · exact pin_cover F _ V ((moved_pin V v F P).mp e.1) _ h
  · exact pin_cover F _ V ((moved_pin V w F P).mp e.2) _ h

end Babai.Alt.Overlap
end
