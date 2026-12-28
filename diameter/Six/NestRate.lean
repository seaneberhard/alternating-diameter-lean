import Six.NestFourier
import Improved.Scale

/-!
# Price of the conjugator power

For the estimate at paper.tex lines 1873–1876 and 2380, a power p+1
suffices when t/m ≥ n^(d + .00001) and d p ≥ 2.1.
-/

noncomputable section
open Equiv Finset GroupDiameter UnitaryRep YoungDiagram Real Diameter250

namespace Six.NestRate
open NestFourier

variable {n m t k p : ℕ} {d a : ℝ} {μ : Law (Perm (Fin n))}

theorem gain (hn : Room n) (hk : 1 ≤ k) (hkt : k ≤ t)
    (hgap : (n:ℝ)^(d+0.00001) * k ≤ t) (hp : 2.1 ≤ d * p)
    (ha : 0 ≤ a) (share : (t.choose k : ℝ) * a ≤ 2) :
    2 * (n:ℝ) * ((n:ℝ)^k * a^p) ≤ 1 := by
  have np := hn.pos
  have hk' : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr hk
  have two : 2 ≤ (n:ℝ)^(0.00001:ℝ) := by
    rw [rpow_def_of_pos np]
    exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
  have copies : 2 * (n:ℝ)^(d*k) ≤ t.choose k := by
    calc
      _ ≤ (n:ℝ)^(0.00001*k:ℝ) * (n:ℝ)^(d*k) :=
        mul_le_mul_of_nonneg_right (two.trans
          (rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [hk']))) (by positivity)
      _ = ((n:ℝ)^(d+0.00001))^k := by
        rw [← rpow_add np,← rpow_mul_natCast np.le]
        congr 1
        ring
      _ ≤ ((t:ℝ)/k)^k :=
        pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mpr hgap) _
      _ ≤ _ := Nat.div_pow_le_choose hkt
  have tiny : (n:ℝ)^(d*k) * a ≤ 1 := by
    linarith only [(mul_le_mul_of_nonneg_right copies ha).trans share]
  have large : 2 * (n:ℝ) * (n:ℝ)^k ≤ ((n:ℝ)^(d*k))^p := by
    calc
      _ ≤ (n:ℝ)^(0.00001:ℝ) * (n:ℝ) * (n:ℝ)^k := by gcongr
      _ = (n:ℝ)^(0.00001 + 1 + k:ℝ) := by
        rw [rpow_add np, rpow_add np, rpow_one, rpow_natCast]
      _ ≤ _ := by
        rw [← rpow_mul_natCast np.le]
        apply rpow_le_rpow_of_exponent_le hn.one.le
        linarith only [hk', mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) k)]
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right large (pow_nonneg ha _)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) tiny

theorem remainder (hn : Room n) (hpd : PositiveDefinite μ) (ht : 2*t ≤ n)
    (hm : m ≤ t) (hgap : (n:ℝ)^(d+0.00001) * m ≤ t) (hp : 2.1 ≤ d * p)
    (htr : fixedTuples t μ ≤ 2) :
    rem (μ^(p+1)) m ≤ (n:ℝ)⁻¹ := by
  have np := hn.pos
  let a := fun Y => tr (specht n Y) μ
  have total : (∑ Y ∈ ofCard n, multiplicity (specht n Y) (tuples n t) * a Y) ≤ 2 := by
    rwa [fixedTuples_eq_tr, tr_eq_sum_specht] at htr
  have nonneg (Y) : 0 ≤ (multiplicity (specht n Y) (tuples n t):ℝ) * a Y :=
    mul_nonneg (Nat.cast_nonneg _) (hpd.tr_nonneg _)
  rw [← one_div, le_div_iff₀ np]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [mul_one, rem, Finset.sum_mul, Finset.mul_sum]
  refine le_trans ?_ total
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun Y => 1 ≤ level Y ∧ level Y ≤ m) (ofCard n)) (fun Y _ _ => nonneg Y))
  refine sum_le_sum fun Y hY => ?_
  obtain ⟨hY,hlo,hhi⟩ := mem_filter.mp hY
  have share := (single_le_sum (fun Y _ => nonneg Y) hY).trans total
  rw [multiplicity_specht_tuples_of_le (mem_ofCard.mp hY) ht, Nat.cast_mul] at share ⊢
  have ap : 0 ≤ a Y := hpd.tr_nonneg _
  have cheap : (t.choose (level Y):ℝ) * a Y ≤ 2 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Nat.one_le_cast.mpr Y.tail.numTableaux_pos)) ap).trans share
  have g := gain hn hlo (hhi.trans hm)
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hhi) (by positivity)).trans hgap) hp ap cheap
  have dim : (Y.numTableaux:ℝ) ≤ (n:ℝ)^(level Y) * Y.tail.numTableaux := by
    exact_mod_cast (Y.numTableaux_le_choose_mul.trans (Nat.mul_le_mul_right _
      (by rw [mem_ofCard.mp hY]; exact Nat.choose_le_pow _ _)))
  have one : (1:ℝ) ≤ t.choose (level Y) := Nat.one_le_cast.mpr (Nat.choose_pos (hhi.trans hm))
  calc
    _ ≤ 2 * (((n:ℝ)^(level Y) * Y.tail.numTableaux * a Y ^ (p+1)) * n) := by
      have := (hpd.pow (p+1)).tr_nonneg (specht n Y)
      gcongr
      exact hpd.tr_pow_le _ (by omega)
    _ = 2 * (n:ℝ) * ((n:ℝ)^(level Y) * a Y ^ p) * (Y.tail.numTableaux * a Y) := by
      rw [pow_succ]
      ring
    _ ≤ _ := by
      rw [mul_assoc (t.choose _ : ℝ)]
      exact mul_le_mul_of_nonneg_right (g.trans one) (by positivity)

end Six.NestRate
