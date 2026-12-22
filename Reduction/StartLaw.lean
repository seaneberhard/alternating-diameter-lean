import Reduction.Rotation
import Reduction.StartFixed

/-! From a single large ball to the opening law.
The subgroup induction in Boot.all_degrees involves only laws.
There is no smaller-degree diameter assumption. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Opening
variable {n : ℕ} {S : Finset (A n)} {R c : ℝ}

/-- The entire initialisation with its sole volume input exposed. -/
theorem from_ball :
    ∃ a b : ℝ, 1 ≤ a ∧ 0 ≤ b ∧
      ∀ n ≥ 1000002, ∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
      ∀ R ≥ (1:ℝ), a * log (n:ℝ)^2 ≤ volume S R →
        Level S ((n:ℝ)^b * R) (start n) := by
  obtain ⟨a,p,ha,hp,run⟩ := Boot.all_degrees Slot.Build.log_law
  refine ⟨a,p+1000011,ha,by positivity,?_⟩
  intro n hn S gen R hr big
  have n1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have up : R ≤ (n:ℝ)^(1000011:ℕ)*R :=
    le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ n1)
  have startData : Boot.Input S a ((n:ℝ)^(1000011:ℕ)*R) :=
    ⟨hr.trans up, big.trans (volume_le (ball_mono up)),fixed_input hn gen hr⟩
  rw [rpow_add (zero_lt_one.trans_le n1),
    show (n:ℝ)^(1000011:ℝ) = (n:ℝ)^(1000011:ℕ) by norm_num,mul_assoc]
  exact run n S _ startData

end Babai.Alt.Opening
end
