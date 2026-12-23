import Improved.Window
import Improved.Seed

noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Sharp
namespace Diameter250
variable {n K : ℕ} {S : Finset (A n)} {q R : ℝ}

lemma pay_rates (q : ℝ) : Charges (plan q) (2061*10^7) (45*10^7) := by
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · norm_num [Parameters.gain,plan,rates,eta,min_def]
  · norm_num [plan,rates,eta]
  rw [show (plan q).C = rates.C by rfl]
  exact charges.price

lemma price_eq {x : ℝ} (z : 0 < x) (q R : ℝ) (K : ℕ) :
    x^q*x^(1/100:ℝ)*x^(2106/1000:ℝ)*(x^(K+10)*R) =
      x^((K:ℝ)+10+2106/1000+1/100+q)*R := by
    rw [← mul_assoc _ _ R, ← Real.rpow_add z,← Real.rpow_add z,
        ← Real.rpow_natCast x (K+10), ← Real.rpow_add z,
        Nat.cast_add, Nat.cast_ofNat]
    rw [show (q+1/100+2106/1000+((K:ℝ)+10)) = K+10+2106/1000+1/100+q by ring]

lemma price_bound {x y z : ℝ} (hx : 0 < x) {q R : ℝ} (hR : 0 ≤ R) {K : ℕ}
    (c : y ≤ x^(1/100:ℝ)) (h : z ≤ x^q*y*x^(2106/1000:ℝ)*(x^(K+10)*R)) :
    z ≤ x^((K:ℝ)+10+2106/1000+1/100+q)*R :=
  h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left c (rpow_pos_of_pos hx q).le)
    (rpow_pos_of_pos hx (2106/1000)).le)
    (by positivity : 0 ≤ (x^(K+10)*R))).trans_eq (price_eq hx q R K))

lemma budget {p : Parameters} (hn : Room n) (hr : 1 ≤ R)
    (w : Window p S ((n:ℝ)^(K+10)*R))
    (cp : Charges p (2061*10^7) (45*10^7))
    (sf : p.stepFactor ≤ (n:ℝ)^(1/100:ℝ)) (co : p.δ = beta) (fin : p.finish = q) :
    diam S ≤ (n:ℝ)^((K:ℝ)+10+2106/1000+1/100+q)*R := by
  have paid := w.pay cp hn.pos
  have ident : ((2061:ℝ)*10^7+45*10^7)*beta = 2106/1000 := by norm_num [beta]
  rw [co,ident,fin] at paid
  exact price_bound (K:=K) (q:=q) hn.pos (zero_le_one.trans hr) sf paid

lemma step_cost (hn : Room n) (q : ℝ) : (plan q).stepFactor ≤ (n:ℝ)^(1/100:ℝ) := by
  have lower : (10:ℝ)^60 ≤ (n:ℝ)^(1/100:ℝ) :=
    hn.long.trans ((le_self_pow₀ (by linarith only [hn.long]) (by decide : (10:ℕ) ≠ 0)).trans
      (hn.spare.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))))
  have bound : (plan q).stepFactor ≤ 10^60 := by
    norm_num [plan,Parameters.stepFactor,rates,max_def]
  exact bound.trans lower

/-- The middle stages cost K+10 for the powers, 2.106 for the two kinds
of progress combined and 0.01 for the final multiplier. -/
theorem after_level (hn : Room n) (hh : cutoff ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ R)
    (level : Level S R (start n)) (hK : 2 ≤ K) (hScale : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (powers : Powers n K) (exit : Exits n q) :
    diam S ≤ (n:ℝ)^((K:ℝ)+10+2106/1000+1/100+q)*R := by
  exact budget (p:=plan q) (S:=S) (K:=K) (R:=R) (q:=q) hn hr
    (window hn hh gen hr level hK hScale powers exit)
    (pay_rates q) (step_cost hn q) rfl rfl

/-- A common numerical interface for the three independent improvements. -/
theorem assemble {p : ℝ} {c : ℕ}
    (hK : 2 ≤ K) (hp : 0 ≤ p) (hu : p ≤ c)
    (price : (K:ℝ)+10+2106/1000+1/100+q+p ≤ c)
    (startLaw : ∀ᶠ n : ℕ in atTop, Seed n p)
    (powers : ∀ᶠ n : ℕ in atTop, Powers n K)
    (exit : ∀ᶠ n : ℕ in atTop, Exits n q) : Bound c := by
  apply uniform_bound
  filter_upwards [eventually_room,eventually_log cutoff,eventually_log (8*((K:ℝ)+10)),
    startLaw,powers,exit] with n hn hh sc init pow close
  intro S gen
  rcases init gen with done | level
  · exact done.trans (rpow_le_rpow_of_exponent_le hn.one.le hu)
  have d := after_level hn hh gen (one_le_rpow hn.one.le hp) level hK sc pow close
  rw [← Real.rpow_add hn.pos] at d
  exact d.trans (rpow_le_rpow_of_exponent_le hn.one.le price)

end Diameter250
