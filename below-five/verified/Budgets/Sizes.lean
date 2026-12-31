import Budgets.Depth

/-!
# Sizes of the batches and pointwise bases

The exponents for the vacancy width and the available batch size
differ by 0.001. We use most, but not all, of this difference in
the allowance below one for the exponent of the batch count.
-/
open Real Filter Finset Equiv Ten.Reload Ten.Law Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain Ten.Passage.Chain.Residual ShortNormal FromSeed WeightedTree Pinned
open scoped Classical
noncomputable section
namespace BatchCost
variable {n : ℕ} {δ β σ C : ℝ}

def a (n : ℕ) := ⌈(log (n:ℝ))^(0.9992:ℝ)⌉₊
def q (n : ℕ) := ⌊(log (n:ℝ))^(1.9964:ℝ)⌋₊
def j (n : ℕ) := 2*a n
def e (n : ℕ) := ⌈4*log (n:ℝ)⌉₊
def scale (n : ℕ) := (log (n:ℝ))^(2.9954:ℝ)

structure Sizes (n : ℕ) : Prop where
  hn : 5 ≤ n
  far : JoinScale.Far (log (n:ℝ))
  big : 10000 ≤ log (n:ℝ)
  slack : 64*log (n:ℝ)^(1.9954:ℝ) ≤ log (n:ℝ)^(1.9964:ℝ)
  margin : 64*log (n:ℝ)^(2.9954:ℝ) ≤ log (n:ℝ)^(2.9956:ℝ)
  cap : 64*log (n:ℝ)^(2.9956:ℝ) ≤ log (n:ℝ)^(2.996:ℝ)

theorem sizes : ∀ᶠ n : ℕ in atTop, Sizes n := by
  filter_upwards [eventually_ge_atTop 5,JoinScale.eventually_far,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 10000),
    logShift (by norm_num : (1.9954:ℝ) < 1.9964) 64,
    logShift (by norm_num : (2.9954:ℝ) < 2.9956) 64,
    logShift (by norm_num : (2.9956:ℝ) < 2.996) 64] with n h f t u v w
  exact ⟨h,f,t,u,v,w⟩

namespace Sizes
variable (s : Sizes n)
include s

theorem one : 1 ≤ (n:ℝ) := by
  have := s.hn
  exact_mod_cast (show 1 ≤ n by omega)

theorem M : 1 ≤ Vacancy.width n ∧ (Vacancy.width n:ℝ) ≤ 2*log (n:ℝ)^(1.9954:ℝ) := by
  have x := s.far.round (by norm_num : (0:ℝ) ≤ 1.9954)
  unfold Vacancy.width
  exact ⟨by exact_mod_cast x.1,x.2.2⟩

theorem base : 1 ≤ e n ∧ (e n:ℝ) ≤ 5*log (n:ℝ) := by
  have p := s.far.pos
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_⟩
  unfold e
  linarith only [s.far.large,Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*log (n:ℝ))]

theorem space : log (n:ℝ)^(1.9964:ℝ) ≤ 2*(q n:ℝ) ∧
    (q n:ℝ) ≤ log (n:ℝ)^(1.9964:ℝ) ∧ 16*Vacancy.width n ≤ q n := by
  have high := one_le_rpow s.far.large (by norm_num : (0:ℝ) ≤ 1.9954)
  have x : log (n:ℝ)^(1.9964:ℝ) < (q n:ℝ)+1 := Nat.lt_floor_add_one _
  have y : (16:ℝ)*Vacancy.width n ≤ q n := by
    linarith only [high,x,s.slack,s.M.2]
  exact ⟨by linarith only [high,x,s.slack],
    Nat.floor_le (rpow_nonneg s.far.pos.le _),by exact_mod_cast y⟩

theorem area : log (n:ℝ)^(2.9956:ℝ) ≤ 2*(a n:ℝ)*q n ∧
    (a n:ℝ)*q n ≤ 2*log (n:ℝ)^(2.9956:ℝ) := by
  have r := (s.far.round (by norm_num : (0:ℝ) ≤ 0.9992)).2
  have x : log (n:ℝ)^(0.9992:ℝ) ≤ (a n:ℝ) := r.1
  have y : (a n:ℝ) ≤ 2*log (n:ℝ)^(0.9992:ℝ) := r.2
  have p := s.far.pos
  rw [show (2.9956:ℝ)=0.9992+1.9964 by norm_num,rpow_add p]
  constructor
  · rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul x s.space.1 (by positivity) (by positivity)
  · rw [← mul_assoc]
    exact mul_le_mul y s.space.2.1 (by positivity) (by positivity)

theorem extra : 2*(depth n:ℝ)*Vacancy.width n ≤ 4*scale n := by
  have p := s.far.pos
  have h : (depth n:ℝ) ≤ log (n:ℝ) := by linarith only [p,depth_le s.one s.big]
  calc
    _ ≤ 2*log (n:ℝ)*(2*log (n:ℝ)^(1.9954:ℝ)) :=
      mul_le_mul (by gcongr) s.M.2 (by positivity) (by positivity)
    _ = _ := by
      unfold scale
      rw [show (2.9954:ℝ)=1+1.9954 by norm_num,rpow_add p,rpow_one]
      ring

theorem total :
    (j n:ℝ)*q n + 2*(Vacancy.width n:ℝ)*e n ≤ log (n:ℝ)^(2.996:ℝ) := by
  have p := s.far.pos
  have f : 2*(Vacancy.width n:ℝ)*e n ≤ 20*(log (n:ℝ))^(2.9954:ℝ) := by
    calc
      _ ≤ 2*(2*log (n:ℝ)^(1.9954:ℝ))*(5*log (n:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left s.M.2 (by norm_num)) s.base.2
          (by positivity) (by positivity)
      _ = _ := by
        rw [show (2.9954:ℝ)=1+1.9954 by norm_num,rpow_add p,rpow_one]
        ring
  unfold j
  push_cast
  linarith only [s.cap,s.margin,s.area.2,f,rpow_nonneg p.le (2.9954:ℝ)]

theorem budget :
    a n*q n+2*depth n*Vacancy.width n < j n*(q n - Vacancy.width n) := by
  have fit := s.space.2.2
  have c : (16:ℝ)*Vacancy.width n ≤ q n := by exact_mod_cast fit
  have h : (a n:ℝ)*q n+2*depth n*Vacancy.width n <
      (j n:ℝ)*(q n - (Vacancy.width n:ℝ)) := by
    have z := s.extra
    unfold j
    unfold scale at z
    push_cast
    linarith only [z,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (a n)),s.area.1,
      s.margin,rpow_pos_of_pos s.far.pos (2.9954:ℝ)]
  rw [←Nat.cast_sub (by omega : Vacancy.width n ≤ q n)] at h
  exact_mod_cast h

#print axioms budget
#print axioms total
end Sizes
end BatchCost
end
