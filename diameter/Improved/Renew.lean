import Improved.Local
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
  diam S ≤ (n:ℝ)^13*r ∨ Level S r (start n)

lemma Outcome.radius (h : Outcome S r) (le : r ≤ R) : Outcome S R :=
  h.imp (fun a => a.trans (mul_le_mul_of_nonneg_left le (by positivity)))
    (fun a => a.radius le)

lemma cap_of_start (hn : Room n) (e : t ≤ start n) : (t:ℝ) ≤ (n:ℝ)^(1/1000:ℝ) :=
  (((Nat.cast_le.mpr e).trans hn.start_le).trans
    (pow_le_pow_right₀ (by linarith only [hn.L]) (by decide : 5 ≤ 10))).trans
    (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)))

lemma pay_early (hn : Room n) (hr : 1 ≤ r) (h : R ≤ n*r)
    (e : diam S ≤ (n:ℝ)^10*(2*R)) : Outcome S r := by
  left
  apply e.trans
  rw [show (13:ℕ) = 10+3 by decide,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := hn.size;omega)
  have big : 2*(n:ℝ) ≤ (n:ℝ)^3 :=
    (mul_le_mul_of_nonneg_right n2 (Nat.cast_nonneg n)).trans
      (by rw [←sq];exact pow_le_pow_right₀ hn.one.le (by decide))
  linarith only [h,mul_le_mul_of_nonneg_right big (zero_le_one.trans hr)]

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

lemma high (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hk : 2000 ≤ k) (hr : 1 ≤ r) (l : Level S r k) (v : k < start n)
    (highVol : (Cheap.cut n k:ℝ)*log (n:ℝ) < volume S (Cheap.factor n k*r)) :
    Outcome S ((n:ℝ)^(11/10:ℝ)*r) := by
  have top := hn.toLarge
  have a := one_le_mul_of_one_le_of_one_le (factor_one (k:=k) top) hr
  have r0 := zero_lt_one.trans_le hr
  have f := mul_le_mul_of_nonneg_right (factor_lt top hk).le r0.le
  have p := hn.pos
  rcases Local.cheap_volume top gen a (l.radius (le_mul_of_one_le_left r0.le
      (factor_one top))) (by omega) v top.spare (cut_start top) (cut_lt top hk)
      highVol (ratio top hk) with e|e
  · exact (pay_early hn hr f e).radius (le_mul_of_one_le_left r0.le
      (one_le_rpow hn.one.le (by norm_num)))
  right
  have t0 := top.start_low
  have tp : 0 < (start n:ℝ) := Nat.cast_pos.mpr (by omega)
  have fp := zero_lt_one.trans_le a
  apply (law_of_transport (top.room le_rfl) (by positivity) e).radius
  apply (transport_price hn (by omega) (zero_le_one.trans a) (cap_of_start hn le_rfl)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (factor_price hn hk) r0.le) (by positivity : 0 ≤ (n:ℝ)^(101/100:ℝ))).trans
  rw [←mul_assoc,←rpow_add p]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) r0.le

lemma renew (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hk : 2000 ≤ k) (hr : 1 ≤ r)
    (l : Level S r k) (kt : k < t) (ht : t ≤ start n)
    (walk : Reaches (ball S r) (Tuples n t)) :
    Outcome S ((n:ℝ)^(11/10:ℝ)*r) ∨ Level S (log (n:ℝ)^15 * boost n k * r) t := by
  by_cases h : volume S (Cheap.factor n k*r) ≤ (Cheap.cut n k:ℝ)*log (n:ℝ)
  · exact .inr (short hn.toLarge ht hr walk h)
  exact .inl (high hn gen hk hr l (kt.trans_le ht) (lt_of_not_ge h))

end Diameter250.Later
