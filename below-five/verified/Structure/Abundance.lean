import Structure.Detector
import Structure.Pins

/-!
# Large classes at the first failure of noncommutation

The only use of the preceding success in this estimate is expressed by
`detects S x`. The gain in the logarithm of the class size is uniform in
both the word x and the chosen points. The exponent at the input is 3.998.
-/
open Real Filter Equiv Finset Ten.Reload Ten.LocalBreak ShortNormal
open scoped Classical
noncomputable section
namespace ShortNormal

def num (n : ℕ) (r : ℝ) := Real.exp ((Real.log (n:ℝ))^r)

theorem logShift {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(log (n:ℝ))^a ≤ (log (n:ℝ))^b := by
  have t := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr h)).comp t).eventually
    (eventually_ge_atTop C),t.eventually (eventually_gt_atTop 0)] with n high pos
  change C ≤ log (n:ℝ)^(b-a) at high
  change 0 < log (n:ℝ) at pos
  apply (mul_le_mul_of_nonneg_right high (rpow_nonneg pos.le a)).trans_eq
  rw [← rpow_add pos,sub_add_cancel]

theorem countRoom :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (q:ℝ) ≤ log (n:ℝ)^(1.9964:ℝ) →
      ((n:ℝ)^q*num n 2.9965)^(reach n) < num n 3.998 := by
  filter_upwards [logShift (show (3.9965:ℝ) < 3.998 by norm_num) 33,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1),eventually_gt_atTop 0] with n high hl hp
  intro q hq
  have np : 0 < (n:ℝ) := by exact_mod_cast hp
  let L := log (n:ℝ)
  have lo : 1 ≤ L := hl
  have lp := zero_lt_one.trans_le lo
  have r : (reach n:ℝ) ≤ 16*L := Nat.floor_le (by positivity)
  have h : (q:ℝ)*L ≤ L^(2.9965:ℝ) := by
    calc
      _ ≤ L^(1.9964:ℝ)*L := mul_le_mul_of_nonneg_right hq lp.le
      _ = L^(2.9964:ℝ) := by
        rw [show (2.9964:ℝ)=1.9964+1 by norm_num,rpow_add lp,rpow_one]
      _ ≤ _ := rpow_le_rpow_of_exponent_le lo (by norm_num)
  apply (log_lt_log_iff (by unfold num; positivity) (exp_pos _)).mp
  unfold num
  rw [log_pow,log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp,log_exp]
  calc
    _ ≤ 16*L*(L^(2.9965:ℝ)+L^(2.9965:ℝ)) :=
       mul_le_mul r (add_le_add h le_rfl) (by change 0 ≤ (q:ℝ)*L+L^(2.9965:ℝ); positivity)
         (by positivity)
    _ = 32*L^(3.9965:ℝ) := by
      rw [show (3.9965:ℝ)=2.9965+1 by norm_num,rpow_add lp,rpow_one]
      ring
    _ < 33*L^(3.9965:ℝ) := mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ ≤ _ := high

theorem powerLoss :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (q:ℝ) ≤ log (n:ℝ)^(1.9964:ℝ) →
      ∀ m a : ℕ, num n 3.998 ≤ (m:ℝ) → m ≤ (n^q*a)^reach n → num n 2.9965 < (a:ℝ) := by
  filter_upwards [countRoom] with n room
  intro q hq m a big small
  by_contra! le
  have bd : (m:ℝ) ≤ ((n:ℝ)^q*a)^reach n := by exact_mod_cast small
  exact (room q hq).not_ge (big.trans (bd.trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left le (by positivity)) _)))

end ShortNormal

namespace Ten.Passage.Chain.Residual

def Abundant {n : ℕ} (D : Law.Gauge (A n)) :=
  ∀ S : Set (A n), (∀ a ∈ S, a⁻¹ ∈ S) →
      (∀ a ∈ S, D.dist a ≤ (n:ℝ)^(1.055:ℝ)) → num n 3.998 ≤ (Fintype.card S:ℝ) →
      ∀ q : ℕ, (q:ℝ) ≤ log (n:ℝ)^(1.9964:ℝ) →
      ∀ (P : Fin q → Fin n) (T : Set (A n)), fibre S (2*(1+reach n)) P ⊆ T →
      ∀ x, D.dist x ≤ (n:ℝ)^(1.092:ℝ) → detects S x →
      num n 2.9965 < ((values T (signal x)).card:ℝ)

theorem abundant :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {ρ : Acting (A n) E} {ξ : E}, Basic ρ ξ → Abundant (ρ.gauge ξ) := by
  filter_upwards [countSignals,powerLoss] with n count loss
  intro E _ _ ρ ξ test S symm cost big q hq P T cover x hx can
  have init := count test S symm cost x hx can
  have compare : (signals S x).card ≤ n^q * (values T (signal x)).card :=
    countFibre P symm (h:=1+reach n) (by omega) cover
  exact loss q hq _ _ big (init.trans (Nat.pow_le_pow_left compare _))

#print axioms abundant
end Ten.Passage.Chain.Residual
end

