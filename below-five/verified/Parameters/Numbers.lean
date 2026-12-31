import Structure.Relative
import Ten.UniformReload

/-!
# The parameters used for joining actions

Write L = log n and u = log L. There are r stages in a block and
w batches in a stage. A batch has b points. The block length is k
and there are m blocks. We use D consecutive logarithmic scales.
-/
open Real Filter
noncomputable section
namespace JoinScale
variable {L : ℝ}

def r (L : ℝ) := ⌈L^(0.993:ℝ)⌉₊
def w (L : ℝ) := ⌈L^(0.007:ℝ)⌉₊
def b (L : ℝ) := ⌈L^(0.994:ℝ)⌉₊
def k (L : ℝ) := r L * w L * b L
def m (L : ℝ) := ⌈10000*L^2/k L⌉₊
def N (L : ℝ) := m L * k L
def D (L : ℝ) := ⌈6*L/log L⌉₊
def t (L : ℝ) := ⌈3*L⌉₊
def A (L : ℝ) : ℝ := 1.98 * k L * log L

structure Far (L : ℝ) : Prop where
  large : 1 ≤ L
  high : 1000 ≤ log L
  margin : 2000000*log L ≤ L^(0.001:ℝ)

theorem far : ∀ᶠ L : ℝ in atTop, Far L := by
  have h : 0 < (0.001:ℝ) := by norm_num
  have bound := (isLittleO_log_rpow_atTop h).bound (by norm_num : (0:ℝ) < 1/2000000)
  filter_upwards [eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1000),
    bound] with L a p cost
  simp only [norm_eq_abs,abs_of_nonneg (log_nonneg a),
    abs_of_nonneg (rpow_nonneg (zero_le_one.trans a) _)] at cost
  exact ⟨a,p,by linarith only [cost]⟩

theorem eventually_far : ∀ᶠ n : ℕ in atTop, Far (log (n:ℝ)) :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually far

namespace Far
variable (s : Far L)
include s

theorem pos : 0 < L := zero_lt_one.trans_le s.large
theorem logpos : 0 < log L := by linarith only [s.high]
theorem slack : 20 ≤ L^(0.001:ℝ) := by linarith only [s.high,s.margin]

theorem round {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ (⌈L^x⌉₊:ℝ) ∧ L^x ≤ (⌈L^x⌉₊:ℝ) ∧ (⌈L^x⌉₊:ℝ) ≤ 2*L^x := by
  have up := one_le_rpow s.large hx
  exact ⟨up.trans (Nat.le_ceil _),Nat.le_ceil _,by
    linarith only [up,Nat.ceil_lt_add_one (show 0 ≤ L^x from zero_le_one.trans up)]⟩

theorem rows : 1 ≤ r L := by
  unfold r
  exact_mod_cast (s.round (by norm_num : (0:ℝ) ≤ 0.993)).1

theorem batches : 1 ≤ w L := by
  unfold w
  exact_mod_cast (s.round (by norm_num : (0:ℝ) ≤ 0.007)).1

theorem width : 1 ≤ b L := by
  unfold b
  exact_mod_cast (s.round (by norm_num : (0:ℝ) ≤ 0.994)).1

theorem block : 0 < k L := Nat.mul_pos (Nat.mul_pos s.rows s.batches) s.width

theorem depth : 0 < D L := Nat.ceil_pos.mpr
  (div_pos (mul_pos (by norm_num) s.pos) s.logpos)

theorem log_depth : 6*L ≤ D L*log L ∧ D L*log L ≤ 6.1*L := by
  have lo : 6*L/log L ≤ D L := Nat.le_ceil _
  have hi : (D L:ℝ) < 6*L/log L + 1 := Nat.ceil_lt_add_one
    (div_nonneg (mul_nonneg (by norm_num) s.pos.le) s.logpos.le)
  refine ⟨(div_le_iff₀ s.logpos).mp lo,?_⟩
  have e : (D L:ℝ)-1 < 6*L/log L := by linarith only [hi]
  have room := s.margin.trans (rpow_le_rpow_of_exponent_le s.large (show (0.001:ℝ) ≤ 1 by norm_num))
  rw [rpow_one] at room
  linarith only [(lt_div_iff₀ s.logpos).mp e,room,s.pos]

#print axioms log_depth
end Far
end JoinScale
end
