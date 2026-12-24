import Improved.Bill

/-!
# Increasing the level

The repeat count depends on the gain of the new law. It has no role
in the volume threshold for starting the prediction argument.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Rates
variable {d h f : ℕ}

open Decoder
variable {S B : Finset (A n)} {r : ℝ} {F : Finset (Fin n)} {μ : Law B}
  {V : A n} {K N t j : ℕ}


def reachExponent : ℝ := 58/10^7

lemma short_repeat : 2*(⌈44/dampen⌉₊:ℝ) ≤ 18^6 := by
  have e := Nat.ceil_lt_add_one (show 0 ≤ 44/dampen by norm_num [dampen])
  exact le_trans (mul_le_mul_of_nonneg_left e.le (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num [dampen])

variable {phase : ScalePoint}

lemma leader (hn : Large n) (hk : 32768 ≤ k) (small : (k:ℝ) < (n:ℝ)^reachExponent)
    (hkn : k+2 ≤ n) (sum : ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ (stride phase)/10*(j:ℝ)) :
    WideSetup n k (k/4) (stride phase) ∧ 8*(k:ℝ) ≤ (n:ℝ)^tick := by
  have ep : 0 < (stride phase) := by unfold stride; linarith only [phase.lo]
  have base : 100*(stride phase) ≤ 1/10 := by unfold stride; linarith only [phase.hi]
  have h : 10^5 ≤ (stride phase)^2*log (n:ℝ) :=
    (show 10^5 ≤ (stride phase)^2*10^20 by unfold stride; nlinarith only [phase.lo,sq_nonneg phase.x]).trans
      (mul_le_mul_of_nonneg_left hn.log (sq_nonneg _))
  have hh : 10^8 ≤ (stride phase)*log (n:ℝ) := by
    linarith only [h,mul_le_mul_of_nonneg_right base (mul_nonneg ep.le hn.plus.le)]
  have high : (1024:ℝ)^6 ≤ (n:ℝ)^(stride phase) := by
    have a : 1024 ≤ (n:ℝ)^((stride phase)/6) := by
      rw [rpow_def_of_pos hn.pos]
      exact le_trans (by linarith only [hh]) (add_one_le_exp _)
    have b := pow_le_pow_left₀ (by norm_num) a 6
    rwa [←rpow_mul_natCast hn.pos.le,show (stride phase)/6*(↑(6:ℕ))=(stride phase) by push_cast;ring] at b
  have enough : 300 + log (n:ℝ) ≤ (n:ℝ)^(((stride phase)/10)) := by
    have l := Real.add_one_le_exp (log (n:ℝ)*((stride phase)/10)/2)
    have t := pow_le_pow_left₀ (show 0 ≤ log (n:ℝ)*((stride phase)/10)/2 + 1 by
      have := hn.plus;positivity) l 2
    rw [sq (exp _),←Real.exp_add,add_halves,← rpow_def_of_pos hn.pos] at t
    linarith only [t,mul_le_mul_of_nonneg_right h hn.plus.le,hh,hn.log]
  have small' : 8*(k:ℝ) ≤ (n:ℝ)^tick := by
    have a : 8 ≤ (n:ℝ)^(tick-reachExponent) := by
      rw [rpow_def_of_pos hn.pos]
      refine le_trans ?_ (add_one_le_exp _)
      unfold tick reachExponent
      linarith only [hn.log]
    rw [←sub_add_cancel tick reachExponent,rpow_add hn.pos]
    exact mul_le_mul a small.le (by positivity) (by positivity)
  have room := small'.trans (rpow_le_rpow_of_exponent_le hn.one.le
    (by unfold tick stride; linarith only [phase.lo] : tick ≤ 180*(stride phase)))
  have b : 2*k ≤ n := by
    have c := room.trans (rpow_le_rpow_of_exponent_le hn.one.le
      (show 180*(stride phase) ≤ 1 by linarith only [base]))
    rw [rpow_one] at c
    exact_mod_cast (by linarith : 2*(k:ℝ) ≤ n)
  exact ⟨⟨hkn,b,by omega,hk,by omega,by omega,ep,room,high,enough,sum,base⟩,small'⟩

theorem forward (cfg : WideSetup n k q (stride phase)) (tiny : 8*(k:ℝ) ≤ (n:ℝ)^tick)
    (hn : Large n) (hr : 0 ≤ r) (sep : Tight S (36*r)) (hk : start n ≤ k) (hK : 2 ≤ K)
    (rich : Usable S r K V N) (law : Level S r k) (fuel : Fuel S r k phase)
    (kt : k ≤ t) (top : (t:ℝ) ≤ k + (advance phase)*q) :
    Level S (18^6*r) t := by
  obtain ⟨d,p⟩ := peak_exists V cfg.one
  have h := funded hn hr cfg.bottom fuel
  have near : (n:ℝ)^(widthRate (stride phase)) ≤ (n:ℝ)^(2/1000:ℝ) :=
    rpow_le_rpow_of_exponent_le hn.one.le (by unfold widthRate stride;linarith only [phase.hi])
  have hf := broad_peak p (wide_room cfg hk h.scale).2 near
  obtain ⟨f⟩ := fitted_forecast cfg hk hK hr rich h p hf
  have four : (512:ℝ)*k ≤ (colour V d).card := calc
    _ = 64*(8*(k:ℝ)) := by ring
    _ ≤ (n:ℝ)^tick * (n:ℝ)^tick := mul_le_mul
      ((show 64 ≤ 8*(k:ℝ) by linarith only [show 32768 ≤ (k:ℝ) by exact_mod_cast cfg.bottom]).trans tiny)
      tiny (by positivity) (by positivity)
    _ ≤ _ := by
      rw [←rpow_add hn.pos]
      exact (rpow_le_rpow_of_exponent_le hn.one.le
        (show tick+tick ≤ 499/1000 by norm_num [tick])).trans hf
  have tq : t ≤ k+q := by
    have e := top.trans (add_le_add_right
      (mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) q) (by unfold advance;linarith only [phase.lo] : (advance phase) ≤ 1)) _)
    exact_mod_cast e
  have lq := cfg.lo
  have lg := cfg.large
  have kp := cfg.bottom
  obtain ⟨μ,hm⟩ := law.2
  refine (level (a:=dampen) hr kt (by omega) (by omega) (by norm_num [dampen])
    (by norm_num [dampen]) μ hm ?_).radius (mul_le_mul_of_nonneg_right short_repeat hr)
  intro j hj tj
  let p' := j-q
  have eq : j = p'+q := by unfold p';omega
  have pk : p' ≤ k := by omega
  have hi : (p':ℝ)+q ≤ k+(advance phase)*q := by
    rw [← Nat.cast_add,← eq]
    exact (Nat.cast_le.mpr tj).trans top
  exact ⟨p',q,eq,together cfg tiny hn hr sep law fuel hf (by exact_mod_cast four) f pk hi hm⟩

theorem jump (hn : Large n)
    (sum : ∃ j : ℕ, (2:ℝ)^j ≤ log (n:ℝ) ∧ 3 ≤ (stride phase)/10*(j:ℝ))
    (hr : 0 ≤ r) (sep : Tight S (36*r)) (hk : start n ≤ k) (hK : 2 ≤ K)
    (rich : Usable S r K V N) (law : Level S r k) (fuel : Fuel S r k phase)
    (small : (k:ℝ) < (n:ℝ)^reachExponent) (kt : k ≤ t)
    (top : (t:ℝ) ≤ (1+(advance phase)/(401/100))*k) :
    Level S (18^6*r) t := by
  have h : 32768 ≤ k := by
    have a : (10000:ℝ)^2 ≤ (k:ℝ) := (pow_le_pow_left₀ (by norm_num) hn.L 2).trans
      ((start_sq _).trans (Nat.cast_le.mpr hk))
    exact_mod_cast (by linarith : (32768:ℝ) ≤ k)
  obtain ⟨cfg,tiny⟩ := leader hn h small law.1 sum
  apply forward cfg tiny hn hr sep hk hK rich law fuel kt
  have a : (100:ℝ)*k ≤ 401*(↑(k/4:ℕ):ℝ) :=
    by exact_mod_cast (by omega : 100*k ≤ 401*(k/4))
  have ok : 0 ≤ advance phase := by unfold advance;linarith only [phase.hi]
  linarith only [top,mul_le_mul_of_nonneg_left a ok]

end Diameter250.Split
