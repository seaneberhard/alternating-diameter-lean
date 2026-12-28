import Six.CycleSample

/-!
# The one-row frequency bound

Paper.tex, lines 132–139. Both moments are expressed at the actual
density of the target set for the second mask.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Diameter250
open Six.CycleInterval Six.CycleSecond Six.CycleProof Six.CycleConcentration
  Six.CycleSample Six.CycleSignal
namespace Six.CycleMean

variable {n m T N : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {u w : A n}
  {U : A n → A n} {D : Finset (Fin n)} {z : Fin n}

def samples (w : A n) (T N : ℕ) (D : Finset (Fin n)) (z : Fin n) (V : A n) : Finset ℕ := by
  classical
  exact (range T).filter (fun i => Row w T N D z i V)

lemma sample_lower (hn : Room n) (law : Spread μ U (start n) (n:ℝ)⁻¹)
    (cov : Coverage w N m) (hD : (10:ℝ)^14 ≤ D.card) (z : Fin n) :
    (window n m:ℝ)*D.card/n - ((window n m:ℝ)*D.card/n)/100000000000 ≤
      μ.mean (fun V => ((samples w (window n m) N D z (U V)).card:ℝ)) := by
  classical
  unfold samples
  rw [μ.mean_count (range (window n m)) (fun i V => Row w (window n m) N D z i (U V))]
  refine le_trans ?_ (sum_le_sum (s := range (window n m)) (fun i hi =>
    CycleSample.lower hn law w N D z (mem_range.mp hi)))
  rw [sum_const,nsmul_eq_mul,card_range]
  let b : ℝ := 1 - 1/1000000000000
  have nonneg : 0 ≤ b := by norm_num [b]
  have erase : b * D.card ≤ ((D.erase z).card:ℝ) := by
    have h : (D.card:ℝ) ≤ (D.erase z).card + 1 := by
      exact_mod_cast (show D.card ≤ (D.erase z).card + 1 by rw [card_erase_eq_ite]; split <;> omega)
    dsimp [b]
    linarith only [h,hD]
  have err : b ≤ 1-(n:ℝ)⁻¹ := sub_le_sub_left ((small_error hn).trans (by norm_num : (1:ℝ)/1000000000000000 ≤ 1/1000000000000)) _
  have bound := mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul (eligible_large hn cov) erase (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_right err (by positivity : 0 ≤ ((n:ℝ)^2)⁻¹))
      (by positivity) (by positivity)) (show 0 ≤ (window n m:ℝ) by positivity)
  refine le_trans ?_ bound
  have np := hn.pos
  calc
    _ = (1-1/100000000000) * ((window n m:ℝ)*D.card/n) := by ring
    _ ≤ b^3 * ((window n m:ℝ)*D.card/n) :=
      mul_le_mul_of_nonneg_right (by norm_num [b]) (by positivity)
    _ = _ := by change _ = _ * ((b*n * _) * _); field_simp

lemma sample_upper (hn : Room n) (law : Spread μ U (start n) (n:ℝ)⁻¹)
    (w : A n) (N T : ℕ) (D : Finset (Fin n)) (z : Fin n) :
    μ.mean (fun V => ((samples w T N D z (U V)).card:ℝ)^2) ≤
      3 * μ.mean (fun V => ((samples w T N D z (U V)).card:ℝ)) +
        (1+1/100000000000)*((T:ℝ)*D.card/n)^2 := by
  classical
  have nonneg : 0 ≤ μ.mean (fun V => ((samples w T N D z (U V)).card:ℝ)) :=
    (μ.const 0).symm.le.trans (μ.mono (fun _ _ => Nat.cast_nonneg _))
  unfold samples at *
  refine (μ.second_count (range T) (fun i V => Row w T N D z i (U V))
    (by positivity : 0 ≤ (1+1/100000000000) * ((D.card:ℝ)/n)^2)
    (fun i hi j hj h => CycleSample.upper hn law w N D z (mem_range.mp hi)
      (mem_range.mp hj) h)).trans (add_le_add ?_ ?_)
  · exact le_mul_of_one_le_left nonneg (by norm_num)
  rw [card_range]
  exact le_of_eq (by ring)

theorem deviation (sc : Scale n m) (law : Spread μ U (start n) (n:ℝ)⁻¹)
    (cov : Coverage w N m) (hd : 3*(m:ℝ)/4 ≤ D.card) (z : Fin n) :
    μ.prob (fun V => ((samples w (window n m) N D z (U V)).card:ℝ) <
      (window n m:ℝ)*D.card/n - ((window n m:ℝ)*D.card/n)/10) ≤ 1/100000000 := by
  have hD : (10:ℝ)^14 ≤ D.card := by linarith only [hd,large_m sc]
  have big : (10:ℝ)^13 ≤ (window n m:ℝ)*D.card/n := by
    have hr := large_rate sc
    unfold CycleTrue.rate at hr
    rw [le_div_iff₀ sc.room.pos] at hr ⊢
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (window n m)),hr,sc.room.pos]
  exact tail μ _ big (by positivity) le_rfl (fun _ _ => Nat.cast_nonneg _)
    (sample_lower sc.room law cov hD z) (sample_upper sc.room law w N _ D z)

end Six.CycleMean
end
