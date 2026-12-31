import Structure.Abundance
import Reduction.Balls

/-!
# Enough words remain after fixing points

The structural step needs the growth theorem with exponent 3.999.
For convenience we use a fixed lower cutoff on the radius. Its logarithm
is one half of the logarithm of the initial radius.
-/
open Real Filter Equiv Finset Ten.Reload Ten.LocalBreak Vtlean.NonVN
open scoped Classical
noncomputable section
namespace ShortNormal

def StrongGrowth : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 5 ≤ n → ∀ S : Finset (A n),
    Subgroup.closure (S : Set (A n)) = ⊤ →
    ∀ R : ℝ, 1 ≤ R → R ≤ ((SimpleGraph.mulCayley (S:Set (A n))).diam:ℝ) →
      c*(log R)^(3.999:ℝ) ≤ log ((ball S R).card:ℝ)

def lower (n : ℕ) := exp ((log (n:ℝ))^(0.9999:ℝ)/2)
def low (n : ℕ) := exp ((log (n:ℝ))^(0.9999:ℝ)/4)

theorem radii :
    ∀ᶠ n : ℕ in atTop, 1 ≤ low n ∧ low n + low n ≤ lower n := by
  filter_upwards [logShift (show (0:ℝ) < 0.9999 by norm_num) (4*log 2)] with n big
  rw [rpow_zero,mul_one] at big
  have two : 2 ≤ low n := by
    unfold low
    apply (log_le_log_iff (by norm_num : (0:ℝ)<2) (exp_pos _)).mp
    rw [log_exp]
    linarith only [big]
  refine ⟨by linarith,?_⟩
  have e : lower n = low n * low n := by
    unfold lower low
    rw [← exp_add]
    congr 1
    ring
  rw [e,← two_mul]
  exact mul_le_mul_of_nonneg_right two (le_trans (by norm_num) two)

theorem subpower {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, num n 0.9999 ≤ (n:ℝ)^ε := by
  filter_upwards [logShift (show (0.9999:ℝ) < 1 by norm_num) (1/ε),
    eventually_gt_atTop 0] with n h large
  have p : 0 < (n:ℝ) := by exact_mod_cast large
  rw [rpow_one,one_div,inv_mul_le_iff₀ hp] at h
  rw [num,rpow_def_of_pos p]
  exact exp_le_exp.mpr (by rw [mul_comm]; exact h)

theorem logBudget {c : ℝ} (pc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (q:ℝ) ≤ (log (n:ℝ))^(2.996:ℝ) →
      (q:ℝ)*log (n:ℝ)+(log (n:ℝ))^(3.998:ℝ) ≤ c*(log (low n))^(3.999:ℝ) := by
  let e := c * ((4:ℝ)⁻¹)^(3.999:ℝ)
  have ep : 0 < e := by unfold e; positivity
  filter_upwards [logShift (show (3.998:ℝ) < 3.9986001 by norm_num) (2/e),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with n high h
  intro q hq
  let L := log (n:ℝ)
  have one : 1 ≤ L := h
  have lp := zero_lt_one.trans_le one
  have a : (q:ℝ)*L ≤ L^(3.998:ℝ) := by
    calc
      _ ≤ L^(2.996:ℝ)*L := mul_le_mul_of_nonneg_right hq lp.le
      _ = L^(3.996:ℝ) := by
        rw [show (3.996:ℝ)=2.996+1 by norm_num,rpow_add lp,rpow_one]
      _ ≤ _ := rpow_le_rpow_of_exponent_le one (by norm_num)
  have b : 2*L^(3.998:ℝ) ≤ e*L^(3.9986001:ℝ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ep] at high
    exact high.trans_eq (mul_comm _ _)
  have r : c*(log (low n))^(3.999:ℝ) = e*L^(3.9986001:ℝ) := by
    rw [low,log_exp,div_eq_mul_inv,mul_rpow (rpow_nonneg lp.le _) (by positivity),
      ← rpow_mul lp.le,show (0.9999:ℝ)*3.999 = 3.9986001 by norm_num]
    unfold e L
    ring
  rw [r]
  change (q:ℝ)*L + L^(3.998:ℝ) ≤ _
  linarith only [a,b]

def RichAt {n : ℕ} (S : Finset (A n)) : Prop :=
  ∀ q : ℕ, (q:ℝ) ≤ (log (n:ℝ))^(2.996:ℝ) → ∀ P : Fin q → Fin n,
    ∀ T : Set (A n), (∀ u ∈ ball S (lower n), pins P u → u ∈ T) →
      num n 3.998 ≤ (Fintype.card T:ℝ)

theorem rich (growth : StrongGrowth) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
      (n:ℝ)^(4.798:ℝ) < ((SimpleGraph.mulCayley (S:Set (A n))).diam:ℝ) → RichAt S := by
  obtain ⟨c,cp,strong⟩ := growth
  filter_upwards [logBudget cp,radii,subpower (show (0:ℝ)<4.798 by norm_num),
    eventually_ge_atTop 5] with n budget radii' top hn
  intro S gen huge q hq P T has
  obtain ⟨pl,fit⟩ := radii'
  have upper : low n ≤ (n:ℝ)^(4.798:ℝ) := by
    apply le_trans _ top
    rw [low,num,exp_le_exp]
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith only [rpow_nonneg (log_nonneg h) (0.9999:ℝ)]
  have g := strong n hn S gen _ pl (upper.trans huge.le)
  let X := ball S (low n)
  have inc : ∀ v ∈ (X:Set (A n)), ∀ u ∈ (X:Set (A n)), pins P (v⁻¹*u) → v⁻¹*u ∈ T := by
    intro v hv u hu pin
    exact has _ (ball_mono fit (mem_ball_mul (by linarith : 0 ≤ low n)
      (by linarith : 0 ≤ low n) (mem_ball_inv hv) hu)) pin
  have step := countPoints P inc
  have eq (U : Set (A n)) (e : (X:Set (A n)) = U) : X.card = Fintype.card U := by
    rw [← Fintype.card_coe X]
    exact Fintype.card_congr (Equiv.cast (congrArg (fun Z : Set (A n) => ↥Z) e))
  have le : X.card ≤ n^q * Fintype.card T := (eq _ rfl).le.trans step
  have le' : (X.card:ℝ) ≤ (n:ℝ)^q*(Fintype.card T:ℝ) := by exact_mod_cast le
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ne : 0 < (X.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show X.Nonempty from ⟨1,by
      exact (mem_ball_iff (by linarith : 0 ≤ low n)).mpr ⟨[],by simp,by simpa using
        (show (0:ℝ) ≤ low n by linarith),rfl⟩⟩)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^q by positivity)
  apply le_trans _ le'
  apply (log_le_log_iff (by unfold num; positivity) ne).mp
  rw [num,log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp]
  exact (budget q hq).trans g

#print axioms rich
end ShortNormal
end

