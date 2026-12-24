import Improved.Buffered
import Reduction.Probability

/-!
# An early exit is paid only if used

The emergency small-support argument already bounds the diameter.
Keep it separate from the cost of producing the initial tuple law.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
namespace Diameter250.Later
variable {n k t : ℕ} {r R : ℝ} {S : Finset (A n)}

def Outcome (S : Finset (A n)) (r : ℝ) : Prop :=
  diam S ≤ (n:ℝ)^11*r ∨ Level S r (start n)

lemma Outcome.radius (h : Outcome S r) (le : r ≤ R) : Outcome S R :=
  h.imp (fun a => a.trans (mul_le_mul_of_nonneg_left le (by positivity)))
    (fun a => a.radius le)

lemma cap_of_start (hn : Room n) (e : t ≤ start n) : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) :=
  (((Nat.cast_le.mpr e).trans hn.start_le).trans
    (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide : 5 ≤ 10))).trans
    (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))

lemma pay_early (h : 2*R ≤ n*r)
    (e : diam S ≤ (n:ℝ)^10*(2*R)) : Outcome S r := by
  left
  apply e.trans
  rw [show (11:ℕ) = 10+1 by decide,pow_succ (n:ℝ) 10,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

open Cheap

lemma factor_price (hn : Room n) (hk : 2000 ≤ k) :
    Cheap.factor n k ≤ (n:ℝ)^(8/100:ℝ) := by
  have l := hn.plus
  have p := hn.pos
  apply (Cheap.factor_le hn.toLarge).trans
  rw [←log_le_log_iff (mul_pos (pow_pos l _) Cheap.boost_pos) (by positivity),
    log_mul (by positivity) Cheap.boost_pos.ne',log_pow,log_rpow p]
  push_cast
  linarith only [hn.logs,Cheap.boost_log hn.toLarge hk,l]

/-- With transport on the initial tuples we use the global mixing
bound only on the branch that already finishes the entire proof. -/
lemma recover (hn : Room n) (quick : EndCost n (9/10000) 8)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ r)
    (reach : Reaches (ball S (12*(start n:ℝ)^2*(2*r+2*r))) (Tuples n (start n))) :
    Outcome S ((n:ℝ)^(1/100:ℝ)*r) := by
  have z := zero_lt_one.trans_le hr
  have p := hn.pos
  have top := hn.toLarge.start_low
  rcases Local.buffered hn (by omega) (hn.toLarge.room le_rfl) z
      (cap_of_start hn le_rfl) reach with ok|big
  · exact .inr ok
  left
  have step := le_mul_of_one_le_left z.le (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 101/100))
  have hd : (n:ℝ)^(1/100:ℝ)*r ≤ (n:ℝ)^(101/100:ℝ)*r :=
    mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) z.le
  have law' := (law_of_transport (hn.toLarge.room le_rfl) (by positivity) reach).radius
    (transport_price hn (by omega) z.le (cap_of_start hn le_rfl))
  apply (Local.afford_exit hn (q:=10) (by norm_num) (by norm_num) le_rfl quick
    (by norm_num) (by norm_num) gen (hr.trans step) law'
    (big.trans (volume_le (ball_mono hd)))).trans
  rw [←rpow_natCast (n:ℝ) 11]
  simp only [←mul_assoc,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) z.le

lemma high (hn : Room n) (quick : EndCost n (9/10000) 8) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hk : 2000 ≤ k) (hr : 1 ≤ r) (l : Level S r k) (v : k < start n)
    (highVol : (Cheap.cut n k:ℝ)*log (n:ℝ) < volume S (Cheap.factor n k*r)) :
    Outcome S ((n:ℝ)^(1/10:ℝ)*r) := by
  have top := hn.toLarge
  have a := one_le_mul_of_one_le_of_one_le (factor_one (k:=k) top) hr
  have r0 := zero_lt_one.trans_le hr
  have p := hn.pos
  have z : 2*(n:ℝ)^(8/100:ℝ) ≤ n := by
    rw [← log_le_log_iff (by positivity) p,log_mul (by norm_num) (by positivity),log_rpow p]
    linarith only [hn.long,log_two_lt_d9]
  have f : 2*(factor n k*r) ≤ n*r := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (factor_price hn hk) (by norm_num)).trans z) r0.le
  rcases Local.cheap_volume top gen a (l.radius (le_mul_of_one_le_left r0.le
      (factor_one top))) (by omega) v top.spare (cut_start top) (cut_lt top hk)
      highVol (ratio top hk) with e|e
  · exact (pay_early f e).radius (le_mul_of_one_le_left r0.le
      (one_le_rpow hn.one.le (by norm_num)))
  apply (recover hn quick gen a e).radius
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (factor_price hn hk) r0.le) (by positivity : 0 ≤ (n:ℝ)^(1/100:ℝ))).trans
  rw [←mul_assoc,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) r0.le

lemma renew (hn : Room n) (quick : EndCost n (9/10000) 8) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hk : 2000 ≤ k) (hr : 1 ≤ r)
    (l : Level S r k) (kt : k < t) (ht : t ≤ start n)
    (walk : Reaches (ball S r) (Tuples n t)) :
    Outcome S ((n:ℝ)^(1/10:ℝ)*r) ∨ Level S (log (n:ℝ)^15 * boost n k * r) t := by
  by_cases h : volume S (Cheap.factor n k*r) ≤ (Cheap.cut n k:ℝ)*log (n:ℝ)
  · exact .inr (short hn.toLarge ht hr walk h)
  exact .inl (high hn quick gen hk hr l (kt.trans_le ht) (lt_of_not_ge h))

end Diameter250.Later
