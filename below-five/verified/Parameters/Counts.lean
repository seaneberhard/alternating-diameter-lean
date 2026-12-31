import Parameters.Numbers

/-!
# Counting points and rows on the logarithmic scale
-/
open Real
noncomputable section
namespace JoinScale.Far
variable {L : ℝ} (s : Far L)
include s

theorem rows_width : L ≤ (r L:ℝ)*w L ∧ (r L:ℝ)*w L ≤ 4*L := by
  have x := s.round (by norm_num : (0:ℝ) ≤ 0.993)
  have y := s.round (by norm_num : (0:ℝ) ≤ 0.007)
  have e : L^(0.993:ℝ)*L^(0.007:ℝ) = L := by rw [← rpow_add s.pos]; norm_num
  unfold r w
  constructor
  · exact e.ge.trans (mul_le_mul x.2.1 y.2.1 (rpow_nonneg s.pos.le _) (by positivity))
  · have p := mul_le_mul x.2.2 y.2.2 (Nat.cast_nonneg _)
      (show 0 ≤ 2*L^(0.993:ℝ) from mul_nonneg (by norm_num) (rpow_nonneg s.pos.le _))
    linarith only [p,e]

theorem batch_loss : (b L:ℝ)*L ≤ k L := by
  rw [k,Nat.cast_mul,Nat.cast_mul,mul_comm (b L:ℝ)]
  exact mul_le_mul_of_nonneg_right s.rows_width.1 (Nat.cast_nonneg _)

theorem k_bound : L^(1.994:ℝ) ≤ k L ∧ (k L:ℝ) ≤ 8*L^(1.994:ℝ) := by
  have x := s.rows_width
  have y := s.round (by norm_num : (0:ℝ) ≤ 0.994)
  have e : L*L^(0.994:ℝ) = L^(1.994:ℝ) := by
    rw [show (1.994:ℝ) = 1+0.994 by norm_num,rpow_add s.pos,rpow_one]
  rw [k,Nat.cast_mul,Nat.cast_mul]
  constructor
  · rw [← e]
    exact mul_le_mul x.1 y.2.1 (rpow_nonneg s.pos.le _) (by positivity)
  · have p := mul_le_mul x.2 y.2.2 (Nat.cast_nonneg _)
      (show 0 ≤ 4*L from mul_nonneg (by norm_num) s.pos.le)
    unfold b
    linarith only [p,e]

theorem points : 10000*L^2 ≤ N L ∧ (N L:ℝ) ≤ 10008*L^2 := by
  have kp : 0 < (k L:ℝ) := by exact_mod_cast s.block
  have a : 10000*L^2/(k L:ℝ) ≤ m L := Nat.le_ceil _
  have b' : (m L:ℝ) < 10000*L^2/(k L:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have c : (m L:ℝ)-1 < 10000*L^2/(k L:ℝ) := by linarith only [b']
  have e : L^(1.994:ℝ) ≤ L^2 := by
    rw [← rpow_natCast L 2]
    exact rpow_le_rpow_of_exponent_le s.large (by norm_num)
  rw [N,Nat.cast_mul]
  exact ⟨(div_le_iff₀ kp).mp a,by linarith only [(lt_div_iff₀ kp).mp c,e,s.k_bound.2]⟩

theorem n_log : log (N L:ℝ) ≤ 2.001 * log L := by
  have p := s.pos
  have z : 10008 ≤ L^(0.001:ℝ) :=
    le_trans (by linarith only [s.margin,s.high] : (10008:ℝ) ≤ L^(0.001:ℝ))
      (rpow_le_rpow_of_exponent_le s.large (by norm_num))
  have h : (N L:ℝ) ≤ L^(2.001:ℝ) := by
    refine s.points.2.trans ((mul_le_mul_of_nonneg_right z (sq_nonneg L)).trans_eq ?_)
    rw [← rpow_natCast L 2,← rpow_add p]
    norm_num
  have q : 0 < (N L:ℝ) := lt_of_lt_of_le (by positivity) s.points.1
  exact (log_le_log q h).trans_eq (log_rpow p _)

theorem few : ((m L:ℝ)*((r L:ℝ)+1))*500 ≤ D L := by
  have rwid : L^(1.001:ℝ) ≤ (w L:ℝ)*b L := by
    have e : L^(1.001:ℝ) = L^(0.007:ℝ)*L^(0.994:ℝ) := by
      rw [← rpow_add s.pos]; norm_num
    rw [e]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (rpow_nonneg s.pos.le _) (by positivity)
  have h : (m L:ℝ)*r L ≤ 10008*L^(0.999:ℝ) := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos s.pos (1.001:ℝ))
    calc
      _ ≤ (m L:ℝ)*r L * ((w L:ℝ)*b L) := mul_le_mul_of_nonneg_left rwid (by positivity)
      _ = (N L:ℝ) := by unfold N k; push_cast; ring
      _ ≤ 10008*L^2 := s.points.2
      _ = _ := by rw [mul_assoc,← rpow_add s.pos]; norm_num
  have rr : 1 ≤ (r L:ℝ) := by exact_mod_cast s.rows
  have bnd : (m L:ℝ)*((r L:ℝ)+1) ≤ 20016*L^(0.999:ℝ) := by
    linarith only [h,mul_le_mul_of_nonneg_left rr (Nat.cast_nonneg (α:=ℝ) (m L))]
  apply le_of_mul_le_mul_right _ s.logpos
  have a := mul_le_mul_of_nonneg_right s.margin (rpow_nonneg s.pos.le (0.999:ℝ))
  have e : L^(0.001:ℝ)*L^(0.999:ℝ) = L := by rw [← rpow_add s.pos]; norm_num
  linarith only [mul_le_mul_of_nonneg_right bnd s.logpos.le,a,e,s.log_depth.1,s.pos]

#print axioms few
end JoinScale.Far
end
