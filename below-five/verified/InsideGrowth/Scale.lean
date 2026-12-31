import InsideGrowth.Cost
import Parameters.Complete
import Structure.Rich

/-!
# Numerical scales for growth inside a subgroup

Use the same subpower scale as in the first failure. Five times
the fourth power of the logarithm suffices to stop a binary chain.
-/
open Finset Real Subgroup Vtlean.NonVN ShortNormal Filter Ten.Reload
open scoped Classical
noncomputable section
namespace SeriesCost
variable {G : Type*} [Group G] {H K : Subgroup G} {A B : Finset G}
    {r R M L : ℝ} {x g : G} {s t k n : ℕ}

def depth (L : ℝ) := ⌈5*L^4⌉₊
def short (n : ℕ) := (ShortNormal.low n)^(1/10:ℝ)
def period (n : ℕ) := 2*(n:ℝ)^(0.533:ℝ)

theorem count (s : JoinScale.Far L) :
    5*L^4 ≤ depth L ∧ (depth L:ℝ) ≤ 6*L^4 := by
  refine ⟨Nat.le_ceil _,?_⟩
  unfold depth
  linarith only [one_le_pow₀ s.large (n:=4),
    Nat.ceil_lt_add_one (show 0 ≤ 5*L^4 by positivity)]

theorem depth_fit (s : JoinScale.Far (log (n:ℝ))) :
    (depth (log (n:ℝ)):ℝ)*short n ≤ ShortNormal.low n := by
  let L := log (n:ℝ)
  have lp : 0 < L := s.pos
  have positive : 0 < (depth L:ℝ) := lt_of_lt_of_le (by positivity) (count s).1
  have cap : log (depth L:ℝ) ≤ log 6 + 4*log L := by
    refine (log_le_log positive (count s).2).trans_eq ?_
    rw [log_mul (by norm_num) (by positivity),log_pow]
    norm_num [L]
  have budget : 2000000*log L ≤ L^(0.9999:ℝ) :=
    s.margin.trans (rpow_le_rpow_of_exponent_le s.large (by norm_num))
  have pos : 0 < ShortNormal.low n := exp_pos _
  rw [short,← log_le_log_iff (mul_pos positive (rpow_pos_of_pos pos _)) pos,
    log_mul positive.ne' (rpow_pos_of_pos pos _).ne',log_rpow pos,ShortNormal.low,log_exp]
  change log (depth L:ℝ) + 1/10*(L^(0.9999:ℝ)/4) ≤ L^(0.9999:ℝ)/4
  linarith only [cap,budget,show 100 ≤ log L by linarith only [s.high],
    log_le_sub_one_of_pos (show (0:ℝ) < 6 by norm_num)]

theorem log_cutoff (s : JoinScale.Far L) (q : ℕ) (hq : (q:ℝ) ≤ L^(2.996:ℝ)) :
    (q:ℝ)*L + L^(3.998:ℝ) < log ((2^depth L:ℕ):ℝ) := by
  have a : (q:ℝ)*L ≤ L^4 := by
    refine (mul_le_mul_of_nonneg_right hq s.pos.le).trans ?_
    rw [← rpow_natCast L 4,← rpow_add_one s.pos.ne']
    exact rpow_le_rpow_of_exponent_le s.large (by norm_num)
  have b : L^(3.998:ℝ) ≤ L^4 := by
    rw [← rpow_natCast L 4]
    exact rpow_le_rpow_of_exponent_le s.large (by norm_num)
  have c : (1:ℝ)/2 ≤ log 2 := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  linarith only [a,b,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (depth L)),
    (count s).1,one_le_pow₀ s.large (n:=4)]

#print axioms depth_fit
#print axioms log_cutoff
end SeriesCost
end
