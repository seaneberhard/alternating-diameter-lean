import Quantitative.Multiscale

/-!
# Paying for shorter lists

The tuples and the volume increase each cost at most a ten-thousandth
of the volume. Charge these directly on every rung.
-/
open Finset Real Vtlean.NonVN
noncomputable section
namespace Babai.Alt.Tails
open Classical Rates

variable {n h m j : ℕ} {J B S : Finset (A n)} {H b t u X r θ a ρ σ : ℝ}

def freshCut (θ E : ℝ) := exp ((1-(θ+1/10000))*E)

lemma rapid_budget_log {E D L : ℝ} (h : 0 ≤ E) (_ht : 0 ≤ θ) (hm : (θ+3/10000)*(m+1:ℝ) ≤ 1)
    (l : L ≤ E/10000) (g : D ≤ (1+1/10000)*E) :
    (m:ℝ)*D + 2*L ≤ (m+1:ℝ)*((1-(θ+1/10000))*E) := by
  linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) h,mul_le_mul_of_nonneg_right hm h,
    mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) m),l]

lemma rapid_record_budget (hn : 1 ≤ n) (ht : 0 ≤ θ) (hm : (θ+3/10000)*(m+1:ℝ) ≤ 1)
    (l : log (n:ℝ) ≤ volume S r/10000)
    (g : volume S (4*r) ≤ (1+1/10000)*volume S r) :
    ((ball S (4*r)).card:ℝ)^m * (n:ℝ)^2 ≤ freshCut θ (volume S r) ^ (m+1) := by
  have c : 0 < ((ball S (4*r)).card:ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1,one_ball _ _⟩)
  unfold freshCut
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_exp]
  push_cast
  exact rapid_budget_log (volume_nonneg _ _) ht hm l g

lemma rapid_terminal {E : ℝ} (hn : 1 ≤ n)
    (hr : 0 ≤ ρ) (hsize : (h:ℝ)*log n ≤ E/10000) (big : exp ((1-θ)*E) ≤ (J.card:ℝ)) :
    freshCut θ E ≤ (J.card:ℝ)*threshold n h ρ := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have nl : 0 ≤ log (n:ℝ) := log_nonneg (Nat.one_le_cast.mpr hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right big (threshold_nn _ _ _))
  rw [threshold,rpow_def_of_pos hp,← exp_add,freshCut,exp_le_exp]
  linarith only [hsize,
    mul_nonneg hr (mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) nl)]

lemma rapid_pack {μ : Law (ball S r)} (hn : Large n) (ht : 0 ≤ θ) (mc : (m:ℝ)+1 ≤ 10^6) (cost : (θ+3/10000)*((m:ℝ)+1) ≤ 1)
    (hR : 0 ≤ r) (sep : Tight S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (g : volume S (4*r) ≤ (1+1/10000)*volume S r)
    (l : log (n:ℝ) ≤ volume S r/10000) (hj : j < m) :
    AvoidLists (ball S r) (freshCut θ (volume S r)) (cutoffAtom n (j+1))⁻¹
      (listLoss n (weight (j+1))) := by
  have k : (↑(j+1:ℕ):ℝ)+1 ≤ (m:ℝ)+1 := add_le_add_left (Nat.cast_le.mpr hj) _
  have pre := (mul_le_mul_of_nonneg_left k (show 0 ≤ θ+3/10000 by positivity)).trans cost
  have x : weight (j+1) * ((↑(j+1:ℕ):ℝ)+1) = 979/10^4 := div_mul_cancel₀ _ (by positivity)
  have y : edge (j+1) * ((↑(j+1:ℕ):ℝ)+1) = 1099/1000 := by
    rw [edge,ite_eq_right (Nat.succ_ne_zero _)]
    exact div_mul_cancel₀ _ (by positivity)
  have z : Test (j+1) (edge (j+1)) (weight (j+1)) :=
    ⟨k.trans mc,by linarith only [x],by linarith only [y]⟩
  have sz : 4 ≤ n := by have := hn.size;omega
  exact tight_lists_of_budget sz hR sep mix (exp_pos _) (by unfold listLoss;positivity)
    (rapid_record_budget (by omega) ht pre l g) (z.tally_cost hn)

namespace Ladder
variable (z : Ladder m (9/10*(θ+3/10000)) ρ σ)
include z

theorem rapid {μ : Law (ball S r)}
    (hn : Large n) (hR : 0 ≤ r)
    (sep : Tight S (4*r)) (mix : μ.Mixes (Tuples n 2) (1/2))
    (ht : 0 ≤ θ) (g : volume S (4*r) ≤ (1+1/10000)*volume S r)
    (ph : 1 ≤ h) (hh : 2*h ≤ n) (l : (h:ℝ)*log n ≤ volume S r/10000)
    (sub : J ⊆ ball S r) (hj : J.Nonempty) (big : exp ((1-θ)*volume S r) ≤ J.card) :
    (Law.uniform hj).Tail (Tuples n h) (threshold n h ρ) (decay n h σ) := by
  have h1 : 1 ≤ n := by have := hn.size;omega
  have sz := (le_mul_of_one_le_left hn.plus.le (Nat.one_le_cast.mpr ph)).trans l
  have price : (θ+3/10000)*(m+1:ℝ) ≤ 1 := by linarith only [z.price]
  have enough : (n:ℝ) ≤ freshCut θ (volume S r) := by
    rw [freshCut,←Real.log_le_iff_le_exp hn.pos]
    have small : θ+3/10000 ≤ 1 := (le_mul_of_one_le_right (show 0 ≤ θ+3/10000 by positivity) (by
      linarith only [Nat.cast_nonneg (α:=ℝ) m] : 1 ≤ (m+1:ℝ))).trans price
    linarith only [sz,volume_nonneg S r,mul_le_mul_of_nonneg_right small (volume_nonneg S r)]
  have a : ∀ W ⊆ ball S r, freshCut θ (volume S r) ≤ (W.card:ℝ) →
      hits W (popular W ((n:ℝ)^(-139/1000:ℝ))) ≤ (n:ℝ)*W.card*(n:ℝ)^(-momentPower) := by
    intro W set b
    unfold momentPower
    exact first_scale hn hR sep set (enough.trans b)
  have t := multiscale (n:=n) (m:=m) (B:=ball S r) (H:=freshCut θ (volume S r))
    h1 (exp_pos _) a (fun j hj => rapid_pack hn ht z.count price hR sep mix g sz hj)
  exact t.tail (by unfold clipCost cutoffAtom atomCap;positivity) sub hj
    (by norm_num [momentPower]) (by unfold threshold;positivity)
    (rapid_terminal h1 z.rho l big) (z.fraction_cost hn hh)

end Ladder
end Babai.Alt.Tails
