import Parameters.Counts
import Actions.Combine

/-!
# Paying for each discrete change of radius
-/
open Real JoinActions
noncomputable section
namespace JoinScale

theorem ledger (L u D r w b m v : ℝ)
    (hD : 0 ≤ D) (hr : 0 ≤ r) (hw : 0 ≤ w) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (high : 1000 ≤ u) (logN : v ≤ 2.001*u) (deep : 6*L ≤ D*u)
    (batch : b*L ≤ r*w*b) (rows : m*(r+1)*500 ≤ D) :
    9*D*(m*(r*w*b)*v) ≤
      10*m*(D*(1.98*(r*w*b)*u)-D*(b*L)-r*(m*(r*w*b)*v+w*b*L)-m*(r*w*b)*v) := by
  have pu : 0 ≤ u := by linarith only [high]
  have a := mul_le_mul_of_nonneg_left logN
    (show 0 ≤ (9*D+10*m*(r+1))*m*(r*w*b) by positivity)
  have c := mul_le_mul_of_nonneg_left batch (show 0 ≤ m*D by positivity)
  have e := mul_le_mul_of_nonneg_left high (show 0 ≤ m*D*(r*w*b) by positivity)
  have g := mul_le_mul_of_nonneg_left rows (show 0 ≤ m*(r*w*b)*u by positivity)
  have i := mul_le_mul_of_nonneg_left deep (show 0 ≤ m*(r*w*b) by positivity)
  linarith only [a,c,e,g,i,show 0 ≤ D*m*(r*w*b)*u by positivity]

theorem Far.balance {n : ℕ} (s : Far (log (n:ℝ))) :
    let L := log (n:ℝ)
    9 * (D L:ℝ) * ceiling (N L) ≤
    10 * (m L:ℝ) * net n (b L) (r L) (w L) (N L) (D L) (A L) := by
  let L := log (n:ℝ)
  have q := ledger L (log L) (D L) (r L) (w L) (b L) (m L) (log (N L:ℝ))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    s.high s.n_log s.log_depth.1 (by simpa only [k,Nat.cast_mul] using s.batch_loss) s.few
  dsimp only
  simp only [net,fee,ceiling,N,k,A,Nat.cast_mul,L] at q ⊢
  exact q

#print axioms Far.balance
end JoinScale
end
