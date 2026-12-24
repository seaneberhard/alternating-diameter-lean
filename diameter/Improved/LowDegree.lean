import Improved.PairGoal

/-!
# Bounded degrees

Retain the old set when taking in-neighbours, so the nominal multiplier
is d+1 even in degree one. The errors involving sd/n telescope since
the increase of the nominal size is exactly sd.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Tri
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r s z e a b : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T Z U V D E : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B} {v g : A n}

lemma small_fees (hn : Tall n) (h : (k:ℝ) ≤ 5*log (n:ℝ)) (p : 10000*s ≤ n)
    (u : e ≤ 40*k*fine n+160*(s/n)) : e ≤ 1/2 := by
  have b : s/(n:ℝ) ≤ 1/10000 := (div_le_iff₀ hn.pos).mpr (by linarith only [p])
  have a : 40*k*fine n ≤ 1/4 := by
    rw [fine,←div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos hn.plus)]
    linarith only [h,mul_le_mul_of_nonneg_right hn.L hn.plus.le]
  linarith only [a,b,u]

namespace Data
variable (c : Data S)

theorem low (esc : Escape S) (l : log (c.d:ℝ) ≤ 80) : False := by
  have p := c.tall.pos
  have t := c.tall.plus
  have q := c.pos
  have dp := zero_lt_one.trans_le c.pos
  have h := Real.exp_le_exp.mpr l
  rw [Real.exp_log dp] at h
  have run (i : ℕ) (m : (i:ℝ) ≤ 5*log (n:ℝ)) : ∃ s e,
      c.Path i (State S s e) ∧ 0 < s ∧ (i:ℝ)/2 ≤ log s ∧
      10000*s ≤ n ∧ e ≤ 40*i*fine n+160*(s/n) := by
    induction i with
    | zero =>
      refine ⟨1,0,c.start,zero_lt_one,by simp,by linarith only [c.tall.huge],?_⟩
      simp only [Nat.cast_zero,mul_zero,zero_mul,zero_add]
      positivity
    | succ i ih =>
      rw [Nat.cast_succ] at m
      have cap : (i:ℝ) ≤ 5*log (n:ℝ) := by linarith only [m]
      obtain ⟨s,e,r,z,logbound,thin,b⟩ := ih cap
      have err := small_fees c.tall cap thin b
      have stop : s*((c.d:ℝ)/n) < exp (-90) := by
        by_contra! enough
        apply r.conclude esc cap err z (by linarith only [thin,z]) enough
        rw [←mul_div_assoc,div_le_iff₀ p]
        have top : (c.d:ℝ) ≤ exp 90 := h.trans (Real.exp_le_exp.mpr (by norm_num))
        rw [mul_comm (exp 90)]
        exact
          mul_le_mul (show s ≤ n by linarith only [thin,z]) top dp.le p.le
      let a := 40*fine n+160*(s*((c.d:ℝ)/n))
      have u := r.more (c.up true z (by linarith only [err]) (le_refl a))
        (State.lasts _ _ _)
      change c.Path (i+1) (State S (s*((c.d:ℝ)+1)) (e+a)) at u
      refine ⟨_,_,u,by positivity,?_,?_,?_⟩
      · rw [Nat.cast_succ,log_mul z.ne' (by positivity)]
        have lo := log_le_log (by norm_num) (show (2:ℝ) ≤ c.d+1 by linarith only [q])
        linarith only [logbound,lo,Real.log_two_gt_d9]
      · have w := stop.le.trans ((exp_le_exp.mpr (by norm_num :
          (-90:ℝ) ≤ -40)).trans far_end)
        rw [←mul_div_assoc,div_le_iff₀ p] at w
        linarith only [w,mul_le_mul_of_nonneg_left q z.le,p]
      rw [Nat.cast_succ]
      unfold a
      simp only [div_eq_mul_inv] at b ⊢
      linarith only [b]
  have m := Nat.ceil_lt_add_one (show 0 ≤ 4*log (n:ℝ) by positivity)
  obtain ⟨s,e,_,z,l',u,_⟩ := run ⌈4*log (n:ℝ)⌉₊ (by linarith only [m,c.tall.L])
  have w := log_le_log z (show s ≤ n by linarith only [u,z])
  linarith only [w,l',t,Nat.le_ceil (4*log (n:ℝ))]

end Data

end Diameter250.Initial.Tri
