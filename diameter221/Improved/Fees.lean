import Improved.Small

/-!
# Error accounting for the initial rotation

The widths here are absolute constants. The O(1/log n) error per step
has bounded sum, while the endpoint errors have a geometric tail.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

open Build
variable {L θ u v b : ℝ} {i j : ℕ}

def fee (L θ : ℝ) (i : ℕ) :=
  20*(L⁻¹ + dropoff (place L θ i) + dropoff (L-place L θ i))

def fees (L θ : ℝ) (i : ℕ) := ∑ u ∈ Icc 1 i, fee L θ u

lemma fees_step (L θ : ℝ) (i : ℕ) :
    fees L θ (i+1) = fees L θ i + fee L θ (i+1) := sum_Icc_succ_top (by omega) _

lemma fees_bound (o : Spin L θ 40 j) (c : i ≤ j) : fees L θ i ≤ 1 := by
  have a := pack_sum (m:=40) o.wide (Icc 1 i) (place L θ)
    (fun u hu => (o.between (mem_Icc.mp hu).1 ((mem_Icc.mp hu).2.trans c)).1.le)
    (fun u hu v hv => o.apart ((mem_Icc.mp hu).2.trans c) ((mem_Icc.mp hv).2.trans c))
  have b := pack_sum (m:=40) o.wide (Icc 1 i) (fun u => L-place L θ u)
    (fun u hu => (o.between (mem_Icc.mp hu).1 ((mem_Icc.mp hu).2.trans c)).2.le)
    (by
      intro u hu v hv d
      rw [sub_sub_sub_cancel_left]
      exact o.apart ((mem_Icc.mp hv).2.trans c) ((mem_Icc.mp hu).2.trans c) d.symm)
  have q : (i:ℝ)*L⁻¹ ≤ 1/40 := by
    rw [←div_eq_mul_inv,div_le_iff₀ o.pos]
    linarith only [o.expense,show (i:ℝ) ≤ j by exact_mod_cast c]
  unfold fees fee
  rw [←Finset.mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel]
  linarith only [q,a,b,dropoff_bound o.wide]

lemma low_error (hn : Tall n) (w : 30 ≤ b) :
    10*((log (n:ℝ))⁻¹+dropoff b) ≤ 1/2 := by
  have e := inv_anti₀ (by norm_num) hn.long
  linarith only [e,dropoff_bound w]

lemma expand_error (hn : Tall n) (p : 0 < v) (w : 30 ≤ b) (c : log v ≤ 1-b)
    (l : (1-5*δ n-5*v)*(v*n) ≤ u) (h : u ≤ v*n) :
    0 < u ∧ |log u-(log v+log (n:ℝ))| ≤ 20*((log (n:ℝ))⁻¹+dropoff b) := by
  have y : v ≤ dropoff b :=
    (exp_log p).symm.le.trans (exp_le_exp.mpr (by linarith only [w,c]))
  have x : δ n ≤ (log (n:ℝ))⁻¹ := le_rfl
  have l0 := hn.plus
  have b0 := dropoff_pos b
  have e : |u-v*n| ≤ 10*((log (n:ℝ))⁻¹+dropoff b)*(v*n) := by
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have z := mul_le_mul_of_nonneg_right
      (show 5*δ n+5*v ≤ 10*((log (n:ℝ))⁻¹+dropoff b) by
        linarith only [x,y,b0,inv_pos.mpr l0]) (mul_pos p hn.pos).le
    linarith only [z,l]
  rw [←log_mul p.ne' hn.pos.ne',show (20:ℝ)=2*10 by norm_num,mul_assoc]
  exact relative_log (mul_pos p hn.pos) (by positivity) (low_error hn w) e

lemma shrink_error (hn : Tall n) (p : 0 < v) (w : 30 ≤ b) (c : b-1 ≤ log v)
    (e : |u-v| ≤ 2*√v+10*(log (n:ℝ))⁻¹*v) :
    0 < u ∧ |log u-log v| ≤ 20*((log (n:ℝ))⁻¹+dropoff b) := by
  have y : exp (-(log v)/2) ≤ dropoff b := exp_le_exp.mpr (by linarith only [c])
  have q := hn.plus
  have z := dropoff_pos b
  have f : |u-v| ≤ 10*((log (n:ℝ))⁻¹+dropoff b)*v := by
    rw [root_ratio p] at e
    linarith only [e,mul_le_mul_of_nonneg_right y p.le,mul_pos z p,
      mul_pos (inv_pos.mpr q) p]
  rw [show (20:ℝ)=2*10 by norm_num,mul_assoc]
  exact relative_log p (by positivity) (low_error hn w) f

end Diameter250.Initial
