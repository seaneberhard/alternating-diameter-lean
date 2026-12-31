import Parameters.Complete

/-!
# Fewer changes of radius suffice in the joined action

A ten in the depth in place of twenty suffices for the entropy
estimate, even with the same block sizes and point budget.
-/
open Real JoinActions
noncomputable section
namespace JoinScale
variable {L : ℝ}

def depth10 (L : ℝ) := ⌈10*L/log L⌉₊

namespace Far
variable (s : Far L)
include s
theorem pos10 : 0 < depth10 L := Nat.ceil_pos.mpr
  (div_pos (mul_pos (by norm_num) s.pos) s.logpos)

theorem logs10 : 10*L ≤ depth10 L*log L ∧ depth10 L*log L ≤ 11*L := by
  have lo : 10*L/log L ≤ depth10 L := Nat.le_ceil _
  have hi : (depth10 L:ℝ) < 10*L/log L + 1 := Nat.ceil_lt_add_one
    (div_nonneg (mul_nonneg (by norm_num) s.pos.le) s.logpos.le)
  refine ⟨(div_le_iff₀ s.logpos).mp lo,?_⟩
  have e : (depth10 L:ℝ)-1 < 10*L/log L := by linarith only [hi]
  linarith only [(lt_div_iff₀ s.logpos).mp e,log_le_sub_one_of_pos s.pos]


theorem few10 : ((m L:ℝ)*((r L:ℝ)+1))*100 ≤ depth10 L := by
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
  linarith only [mul_le_mul_of_nonneg_right bnd s.logpos.le,a,e,s.logs10.1,s.pos]


end Far

theorem ledger10 (L u depth10 r w b m v : ℝ)
    (hD : 0 ≤ depth10) (hr : 0 ≤ r) (hw : 0 ≤ w) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (high : 1000 ≤ u) (logN : v ≤ 2.001*u) (deep : 10*L ≤ depth10*u)
    (batch : b*L ≤ r*w*b) (rows : m*(r+1)*100 ≤ depth10) :
    9*depth10*(m*(r*w*b)*v) ≤
      10*m*(depth10*(1.98*(r*w*b)*u)-depth10*(b*L)-r*(m*(r*w*b)*v+w*b*L)-m*(r*w*b)*v) := by
  have pu : 0 ≤ u := by linarith only [high]
  have a := mul_le_mul_of_nonneg_left logN
    (show 0 ≤ (9*depth10+10*m*(r+1))*m*(r*w*b) by positivity)
  have c := mul_le_mul_of_nonneg_left batch (show 0 ≤ m*depth10 by positivity)
  have e := mul_le_mul_of_nonneg_left high (show 0 ≤ m*depth10*(r*w*b) by positivity)
  have g := mul_le_mul_of_nonneg_left rows (show 0 ≤ m*(r*w*b)*u by positivity)
  have i := mul_le_mul_of_nonneg_left deep (show 0 ≤ m*(r*w*b) by positivity)
  linarith only [a,c,e,g,i,show 0 ≤ depth10*m*(r*w*b)*u by positivity]

theorem Far.balance10 {n : ℕ} (s : Far (log (n:ℝ))) :
    let L := log (n:ℝ)
    9 * (depth10 L:ℝ) * ceiling (N L) ≤
    10 * (m L:ℝ) * net n (b L) (r L) (w L) (N L) (depth10 L) (A L) := by
  let L := log (n:ℝ)
  have q := ledger10 L (log L) (depth10 L) (r L) (w L) (b L) (m L) (log (N L:ℝ))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    s.high s.n_log s.logs10.1 (by simpa only [k,Nat.cast_mul] using s.batch_loss) s.few10
  dsimp only
  simp only [net,fee,ceiling,N,k,A,Nat.cast_mul,L] at q ⊢
  exact q

#print axioms Far.balance10
end JoinScale
end
