import Improved.Moving
import Improved.Seed

noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Sharp
namespace Diameter250
variable {n K : ℕ} {S : Finset (A n)} {q R : ℝ}

lemma price_eq {x : ℝ} (z : 0 < x) (q R : ℝ) :
    x^q*x^(1/1000:ℝ)*x^(1002/1000:ℝ)*(x^(2001/1000:ℝ)*R) =
      x^((2001:ℝ)/1000+1002/1000+1/1000+q)*R := by
    rw [← mul_assoc _ _ R, ← Real.rpow_add z,← Real.rpow_add z,
        ← Real.rpow_add z]
    rw [show (q+1/1000+1002/1000+(2001/1000)) = 2001/1000+1002/1000+1/1000+q by ring]

lemma price_bound {x y z : ℝ} (hx : 0 < x) {q R : ℝ} (hR : 0 ≤ R)
    (c : y ≤ x^(1/1000:ℝ)) (h : z ≤ x^q*y*x^(1002/1000:ℝ)*(x^(2001/1000:ℝ)*R)) :
    z ≤ x^((2001:ℝ)/1000+1002/1000+1/1000+q)*R :=
  h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left c (rpow_pos_of_pos hx q).le)
    (rpow_pos_of_pos hx (1002/1000)).le)
    (by positivity : 0 ≤ (x^(2001/1000:ℝ)*R))).trans_eq (price_eq hx q R))

lemma step_cost (hn : Room n) : (18:ℝ)^6 ≤ (n:ℝ)^(1/1000:ℝ) := by
  have lower : (10:ℝ)^60 ≤ (n:ℝ)^(1/1000:ℝ) :=
    hn.long.trans ((le_self_pow₀ (by linarith only [hn.long]) (by decide : (10:ℕ) ≠ 0)).trans
      (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))))
  exact le_trans (by norm_num) lower

/-- The power family costs 2.001. The moving sum charges 1.002 for
volume and level growth together. The last factor of 18^6 costs 0.001. -/
theorem after_level (hn : Room n) (hh : cutoff ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ R)
    (level : Level S R (start n)) (hK : 2 ≤ K) (_hScale : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (powers : Powers n K) (exit : Exits n q) :
    diam S ≤ (n:ℝ)^((2001:ℝ)/1000+1002/1000+1/1000+q)*R := by
  exact price_bound (q:=q) hn.pos (zero_le_one.trans hr) (step_cost hn)
    (Moving.cost hn hh hK gen hr level powers exit)

/-- A common numerical interface for the three independent improvements. -/
theorem assemble {p : ℝ} {c : ℕ}
    (hK : 2 ≤ K) (hp : 0 ≤ p) (hu : 18 ≤ c)
    (price : (2001:ℝ)/1000+1002/1000+1/1000+q+p ≤ c)
    (startLaw : ∀ᶠ n : ℕ in atTop, Seed n p)
    (powers : ∀ᶠ n : ℕ in atTop, Powers n K)
    (exit : ∀ᶠ n : ℕ in atTop, Exits n q) : Bound c := by
  apply uniform_bound
  filter_upwards [eventually_room,eventually_log cutoff,eventually_log (8*((K:ℝ)+10)),
    startLaw,powers,exit] with n hn hh sc init pow close
  intro S gen
  rcases init gen with done | level
  · rw [Real.rpow_natCast]
    exact done.trans (pow_le_pow_right₀ hn.one.le hu)
  have d := after_level hn hh gen (one_le_rpow hn.one.le hp) level hK sc pow close
  rw [← Real.rpow_add hn.pos] at d
  exact d.trans (rpow_le_rpow_of_exponent_le hn.one.le price)

end Diameter250
