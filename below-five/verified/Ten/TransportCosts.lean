import Ten.TupleLetterTests

/-!
# Bounds on the word lengths of the two short lifts
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def marginH (n : ℕ) := ⌈100*log (n:ℝ)^2⌉₊
def countH (n : ℕ) := ⌈(((marginH n:ℝ)^5)+1)*(log (n:ℝ)^2+1)⌉₊

theorem shortPathCost : ∀ᶠ n : ℕ in atTop, 122*(countH n:ℝ) ≤ pathCost n := by
  filter_upwards [scaleExp_constant (122*(5*101^5)),eventually_ge_atTop 4] with n one hn
  have a := highLog hn
  have b := one_le_pow₀ a (n:=2)
  have m : (marginH n:ℝ) ≤ 101*log (n:ℝ)^2 := by
    unfold marginH
    linarith only [b,Nat.ceil_lt_add_one (show 0 ≤ 100*log (n:ℝ)^2 by positivity)]
  have p := pow_le_pow_left₀ (Nat.cast_nonneg _) m 5
  have e : (countH n:ℝ) ≤ 5*101^5*log (n:ℝ)^12 := by
    let u := (101*log (n:ℝ)^2)^5
    have q : 1 ≤ u := one_le_pow₀ (by linarith only [b])
    have t := mul_le_mul_of_nonneg_right (show (marginH n:ℝ)^5+1 ≤ 2*u by
      linarith only [show _ ≤ u from p,q]) (show 0 ≤ log (n:ℝ)^2+1 by positivity)
    have c := Nat.ceil_lt_add_one (show 0 ≤ ((marginH n:ℝ)^5+1)*(log (n:ℝ)^2+1) by positivity)
    have d := le_mul_of_one_le_right (zero_le_one.trans q) b
    unfold countH
    unfold u at q t d
    linarith only [t,c,d,q]
  have t := mul_le_mul one (pow_le_pow_left₀ (log_natCast_nonneg n) (log_scale n) 12)
    (pow_nonneg (log_natCast_nonneg n) _) (scaleExp_pos n 1).le
  rw [scaleExp_power,scaleExp_mul] at t
  exact le_trans (by linarith only [e] :
    122*(countH n:ℝ) ≤ 122*(5*101^5)*log n^12) (t.trans (scaleExp_mono _ (by norm_num)))

theorem roomSmallLetters : ∀ᶠ n : ℕ in atTop,
    (2+4*(n:ℝ))*seedRadius n ≤ (n:ℝ)^(1.00000005:ℝ) ∧
    2*seedRadius n ≤ (n:ℝ)^(3.1:ℝ) := by
  filter_upwards [shiftPower (by norm_num : (1.000000005:ℝ)<1.00000005) 6,
    shiftPower (by norm_num : (0.000000005:ℝ)<3.1) 2,
    eventually_ge_atTop 1] with n fit small hn
  refine ⟨?_,small⟩
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p := zero_lt_one.trans_le np
  have m := mul_le_mul_of_nonneg_right (show 2+4*(n:ℝ) ≤ 6*n by linarith)
    (rpow_pos_of_pos p 0.000000005).le
  rw [show (1.000000005:ℝ)=0.000000005+1 by norm_num,rpow_add_one p.ne',mul_comm (_ ^ _)] at fit
  rw [mul_assoc 6] at m
  exact m.trans fit

end Chain

end Ten.Passage
end

/-!
## Powering a fixed spectral gap up to the starting degree
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three Ten.Interval
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
open Reduce Asym
namespace Chain
universe v
variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g : L}
    {D : Law.Gauge L} {R S W V u x y z s α β P B M Q ε c d ω : ℝ}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E}

variable {a b h r f i j l q : ℝ}

variable {δ w v₀ α₀ : ℝ}

variable {A : Finset L} {x₁ x₂ x₃ : Fin k ↪ Fin n} {d₀ d₁ r₀ H₀ : ℝ}

open Ten.Markers
variable {a₀ b₀ i₀ j₀ : Fin n} {U V₀ : Finset (Fin n)}

def walkReps (n : ℕ) := ⌈log (n:ℝ)^7⌉₊

theorem walkBound (pos : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 2*(walkReps n:ℝ) ≤ listCost n ∧
      ∀ k ≤ Start.first n, 11*(k:ℝ)*log (n:ℝ) ≤ (walkReps n:ℝ)*(δ/2) := by
  have t : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4,t.eventually (eventually_ge_atTop (44000000/δ)),
    scaleExp_constant 4] with n h price fit
  have a := highLog h
  have p := zero_lt_one.trans_le a
  constructor
  · have e : (walkReps n:ℝ) ≤ 2*log (n:ℝ)^7 := by
      unfold walkReps
      linarith only [one_le_pow₀ a (n:=7), Nat.ceil_lt_add_one (show 0 ≤ log (n:ℝ)^7 by positivity)]
    have j := mul_le_mul fit (pow_le_pow_left₀ p.le (log_scale n) 7)
      (pow_nonneg p.le _) (scaleExp_pos n 1).le
    rw [scaleExp_power,scaleExp_mul] at j
    exact le_trans (by linarith only [e] : 2*(walkReps n:ℝ) ≤ 4*log n^7)
      (j.trans (scaleExp_mono _ (by norm_num)))
  intro k hk
  have b := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk).trans (firstLengths a).2) p.le
  have c := (div_le_iff₀ pos).mp (le_trans price
    (le_self_pow₀ a (by decide : (4:ℕ) ≠ 0)))
  have u := mul_le_mul_of_nonneg_right c (pow_nonneg p.le 3)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (half_pos pos).le)
  linarith only [u,b]

end Chain

end Ten.Passage
end

#print axioms Ten.Passage.Chain.shortPathCost
#print axioms Ten.Passage.Chain.roomSmallLetters
#print axioms Ten.Passage.Chain.walkBound
