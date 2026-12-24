import Improved.LowDegree

/-!
# Summing the errors along a short rotation

At an interior position p of the rotation the operation costs a uniform
O(1/log n) plus an exponentially decreasing function of the distance
to the nearer endpoint. Distinct positions are separated, so the second
sum is bounded by two geometric series.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

open Build
variable {L θ : ℝ} {j i : ℕ}

def charge (L p : ℝ) := 17*L⁻¹ + 160*(dropoff p + dropoff (L-p))

def fees (L θ : ℝ) (i : ℕ) :=
  ∑ j ∈ range i, charge L (place L θ (j+1))

lemma modest (a : Spin L θ 40 k) (e : i ≤ k) : fees L θ i ≤ 1/2 := by
  have b {j : ℕ} (h : j ∈ range i) : j+1 ≤ k := by have := mem_range.mp h;omega
  have l := pack_sum (by norm_num : (30:ℝ) ≤ 40) (range i)
    (fun j => place L θ (j+1)) (m:=40)
    (fun _ h => (a.between (by omega) (b h)).1.le)
    (fun _ h _ u f => a.apart (b h) (b u) (by omega))
  have r := pack_sum (by norm_num : (30:ℝ) ≤ 40) (range i)
    (fun j => L - place L θ (j+1)) (m:=40)
    (fun _ h => (a.between (by omega) (b h)).2.le)
    (by
      intro i h j u f
      rw [show L-place L θ (i+1)-(L-place L θ (j+1)) =
        place L θ (j+1)-place L θ (i+1) by ring]
      exact a.apart (b u) (b h) (by omega))
  have t : (i:ℝ)*L⁻¹ ≤ 1/40 := by
    rw [←div_eq_mul_inv,div_le_iff₀ a.pos]
    linarith only [a.expense,Nat.cast_le (α:=ℝ) |>.mpr e]
  unfold fees charge
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_add_distrib]
  linarith only [l,r,t,dropoff_bound (by norm_num : (30:ℝ) ≤ 40)]

lemma pay_up (hn : Tall n) (h : b = s*(d:ℝ)) (p : log b = z)
    (bp : 0 < b) (high : 40 < log (n:ℝ)-z) :
    40*fine n+160*(s*((d:ℝ)/n)) ≤ charge (log (n:ℝ)) z := by
  have q : b/(n:ℝ) ≤ dropoff (log (n:ℝ)-z) := by
    rw [dropoff,←Real.log_le_iff_le_exp (div_pos bp hn.pos),
      log_div bp.ne' hn.pos.ne',p]
    linarith only [high]
  unfold charge
  rw [←mul_div_assoc,←h]
  linarith only [q,fee_base hn,inv_pos.mpr hn.plus,dropoff_pos z]

lemma pay_down {z : ℝ} (p : log b = z) (bp : 0 < b) :
    4*√b+17*(L⁻¹*b) ≤ charge L z*b := by
  have h : √b ≤ dropoff z*b := by
    rw [←log_le_log_iff (sqrt_pos_of_pos bp) (mul_pos (dropoff_pos _) bp),
      log_mul (dropoff_pos _).ne' bp.ne',log_sqrt bp.le,dropoff,log_exp,p]
    linarith only
  unfold charge
  linarith only [h,mul_pos (dropoff_pos (L-z)) bp,mul_pos (dropoff_pos z) bp]

namespace Data
variable (c : Data S)

lemma rotate (r : Spin (log (n:ℝ)) (log (c.d:ℝ)) 40 k) (h : i ≤ k) :
    c.Path i (State S (exp (place (log (n:ℝ)) (log (c.d:ℝ)) i))
      (fees (log (n:ℝ)) (log (c.d:ℝ)) i)) := by
  induction i with
  | zero => simpa only [place_zero,exp_zero,fees,range_zero,sum_empty] using c.start
  | succ i ih =>
    have e : i ≤ k := by omega
    have m := ih e
    have err := (modest r e).trans (by norm_num : (1:ℝ)/2 ≤ 1)
    have p := zero_lt_one.trans_le c.pos
    have t := c.tall.pos
    let z := place (log (n:ℝ)) (log (c.d:ℝ)) (i+1)
    have a : fees (log (n:ℝ)) (log (c.d:ℝ)) (i+1) =
        fees (log (n:ℝ)) (log (c.d:ℝ)) i + charge (log (n:ℝ)) z := sum_range_succ _ _
    rw [a]
    refine m.more (P₂:=State S _ _) ?_ (State.lasts _ _ _)
    rcases r.step i with b|b
    · have u := congrArg exp b
      rw [exp_add,exp_log p] at u
      have f := pay_up c.tall u (log_exp z) (exp_pos _) (r.between (by omega) h).2
      rw [u]
      intro T x y a
      exact c.up false (exp_pos _) err f a
    have u := congrArg exp b
    rw [exp_sub,exp_add,exp_log p,exp_log t,mul_div_assoc] at u
    intro T x y a
    exact c.down (exp_pos _) err u (pay_down (log_exp z) (exp_pos _)) a

end Data

end Diameter250.Initial.Tri
