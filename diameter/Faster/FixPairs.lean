import Thirteen.Account

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Faster
open Classical

/-- Each pair on which the two words agree gives two fixed letters of their quotient. -/
theorem fix_pairs {n : ℕ} {S : Finset (A n)} {a b : A n}
    (hn : Room n) (sep : XIII.Separated804 S ((n:ℝ)^(231/100:ℝ)))
    (ha : a ∈ ball S ((n:ℝ)^(1/1000:ℝ))) (hb : b ∈ ball S ((n:ℝ)^(1/1000:ℝ)))
    (hne : a ≠ b) :
    (((Finset.univ : Finset (Tuples n 2)).filter (fun x => a • x = b • x)).card : ℝ) ≤
      (n:ℝ)^(1608/1000:ℝ) := by
  have htwo : 2 ≤ log (n:ℝ)^10 :=
    (by norm_num : (2:ℝ) ≤ 10000^10).trans (pow_le_pow_left₀ (by norm_num) hn.L 10)
  have hr : (n:ℝ)^(1/1000:ℝ) + (n:ℝ)^(1/1000:ℝ) ≤ (n:ℝ)^(231/100:ℝ) := by
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right htwo (rpow_pos_of_pos hn.pos _).le).trans
      (hn.power (by norm_num))
  have hr0 : 0 ≤ (n:ℝ)^(1/1000:ℝ) := (rpow_pos_of_pos hn.pos _).le
  have hq := ball_mono hr (mem_ball_mul hr0 hr0 (mem_ball_inv hb) ha)
  have hf := (sep _ hq (fun e => hne (inv_mul_eq_one.mp e).symm)).le
  let F := fixed (b⁻¹*a)
  have count : ((Finset.univ : Finset (Tuples n 2)).filter
      (fun x => a • x = b • x)).card ≤ (F ×ˢ F).card := by
    refine Finset.card_le_card_of_injOn (fun x : Tuples n 2 => (x 0, x 1)) ?_ ?_
    · intro x hx
      have he := (Finset.mem_filter.mp hx).2
      have hit (i : Fin 2) : x i ∈ F := by
        have eq : a.val (x i) = b.val (x i) := congrArg (fun y : Tuples n 2 => y i) he
        exact mem_fixed.mpr (b.val.symm_apply_eq.mpr eq)
      exact Finset.mem_product.mpr ⟨hit 0, hit 1⟩
    intro x _ y _ e
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  rw [Finset.card_product] at count
  have bound : (F.card : ℝ) * F.card ≤ (n:ℝ)^(1608/1000:ℝ) := by
    apply (mul_le_mul hf hf (Nat.cast_nonneg F.card) (rpow_pos_of_pos hn.pos _).le).trans
    rw [← Real.rpow_add hn.pos]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  exact le_trans (by exact_mod_cast count) bound

end Diameter250.Faster
