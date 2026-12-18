import Reduction.Rotation

/-!
# The permutation argument with its sole volume hypothesis exposed

This file omits the final invocation of the simple-group growth theorem.
There is no diameter induction. The initial tuple law comes from the
rank argument in Boot.all_degrees, whose induction only involves laws.
-/

open Real Vtlean.NonVN
noncomputable section
namespace Babai
open Alt

/-- Cost of the permutation steps once the first log-fourth-power law is available. -/
theorem after_initial_law :
    ∃ d : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ S : Finset (A n),
      Subgroup.closure (S : Set (A n)) = ⊤ → ∀ R ≥ (1:ℝ),
      Level S R (start n) → diam S ≤ (n:ℝ)^d * R := by
  obtain ⟨p,_,_,prom⟩ := promotion_exists 0 0
  obtain ⟨N₀,hready⟩ := ready_eventually p (10^12)
  obtain ⟨N₁,term⟩ := volume_exit p.δ p.d0 p.d1
  obtain ⟨f,N₂,fix⟩ := fixed_exit
  let K : ℕ := 10^12
  let b := Alt.Finish.exponent (Alt.Finish.expense p.δ)
  let a := max b (f+1)
  let w := { p with finish := a }
  refine ⟨a + Radius.cost (1+p.gain) p.stepFactor + ((K+10:ℕ):ℝ),
    max N₀ (max N₁ N₂), ?_⟩
  intro n hn S gen R hr level
  have g := hready n (by omega)
  have large := g.large
  have n1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have gate : Gates w S R K := by
    refine ⟨by omega, g.scale, g.rounding, hr, level, ?_, ?_, ?_⟩
    · intro r h lev high
      exact (term n (by omega) S gen r (hr.trans h) lev high).trans
        (mul_le_mul_of_nonneg_right
          (rpow_le_rpow_of_exponent_le n1 (le_max_left b (f+1)))
          (zero_le_one.trans (hr.trans h)))
    · intro r h hard
      by_contra bad
      have fin := fix n (by omega) S gen (36*r) (by linarith)
        (level.radius (by linarith)) bad
      apply hard.not_ge
      have hf : (n:ℝ)^f * (36*r) ≤ (n:ℝ)^(f+1)*r := by
        rw [rpow_add (zero_lt_one.trans_le n1),rpow_one,← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast large) (by positivity)) (by linarith)
      exact (fin.trans hf).trans (mul_le_mul_of_nonneg_right
        (rpow_le_rpow_of_exponent_le n1 (le_max_right b (f+1))) (by linarith))
    intro r h k hk lev small y m rich
    exact prom (by linarith [g.scale]) g.height g.rounding (by omega) (by linarith)
      hk lev small rich
  apply (gate.window le_rfl).finish.trans
  have pos := zero_lt_one.trans_le n1
  rw [rpow_add pos, rpow_add pos a, rpow_natCast, mul_assoc]
  exact le_of_eq (by simp only [w, Parameters.gain, Parameters.stepFactor]; ring)

/-- Arbitrary supplied volume radius. Only its first power is charged. -/
theorem alternating_volume_reduction :
    ∃ a : ℝ, 1 ≤ a ∧ ∃ d : ℕ, ∀ n ≥ 3, ∀ S : Finset (A n),
      Subgroup.closure (S : Set (A n)) = ⊤ → ∀ R ≥ (1:ℝ),
      a * log (n:ℝ)^2 ≤ volume S R → diam S ≤ (n:ℝ)^d * R := by
  obtain ⟨a,b,ha,hb,law⟩ := Boot.all_degrees Slot.Build.log_law
  obtain ⟨d,N,finish⟩ := after_initial_law
  let D := max (max N 1000002) ⌈d + b + 1000011⌉₊
  refine ⟨a,ha,D,?_⟩
  intro n n3 S gen R hr hv
  have n1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have np := zero_lt_one.trans_le n1
  by_cases small : n ≤ D
  · exact (crude gen).trans ((pow_le_pow_right₀ n1 small).trans
      (le_mul_of_one_le_right (by positivity) hr))
  have hn : 1000002 ≤ n := by unfold D at small; omega
  have hN : N ≤ n := by unfold D at small; omega
  have hR : R ≤ (n:ℝ)^(1000011:ℕ)*R :=
    le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ n1)
  have dat : Boot.Input S a ((n:ℝ)^(1000011:ℕ)*R) := by
    refine ⟨hr.trans hR,hv.trans (volume_le (ball_mono hR)),?_⟩
    apply (fixed_level gen (k:=1000000) hn).radius
    exact (le_mul_of_one_le_right (by positivity) hr).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ n1))
  have law' := law n S _ dat
  have bound := finish n hN S gen _
    (one_le_mul_of_one_le_of_one_le (one_le_rpow n1 hb) (hr.trans hR)) law'
  have hD : d+b+1000011 ≤ (D:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  apply bound.trans
  have u := mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le n1 hD)
    (zero_le_one.trans hr)
  rw [rpow_add np,rpow_add np d,rpow_natCast,
    show (n:ℝ)^(1000011:ℝ) = (n:ℝ)^(1000011:ℕ) by norm_num] at u
  rwa [mul_assoc, mul_assoc] at u

end Babai
