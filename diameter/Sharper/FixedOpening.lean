import GridGap
import TensorPass
import LazyStep
import ProfileCases
import EarlyCase

/-! The opening induction uses the previous law in the auxiliary half of
the walk. The word radius includes all repetitions. -/
noncomputable section
open Real Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.FixedOpening
open Core

theorem step (p : ℕ) (hp : 2 ≤ p) : Rise.Step p := by
  let : Nonempty (Fin p) := ⟨⟨0,by omega⟩⟩
  obtain ⟨ε,he,grid⟩ := GridGap.strong (P:=Fin p) (C:=4) (m:=1/4)
    (by simpa using hp) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨η,hη,tensor⟩ := TensorPass.tensor_pass p hp ε he
  let δ := min (η/8) (1/8)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_room, eventually_ge_atTop (p+3), grid, tensor] with n hn fit test pass
  intro S R r far hr hr' short big level
  obtain ⟨hpn, μ, mix⟩ := level
  let : NeZero n := ⟨by omega⟩
  apply LazyStep.next_level hn hp fit hr hr' mix hδ (min_le_right _ _)
  intro f unit zero cost
  have two : μ.Mixes (Tuples n 2) (precision n 2) :=
    (marginal mix hpn hp).weaken (precision_le (by omega) hp)
  have price : 8*δ ≤ η := by
    have b : δ ≤ η/8 := min_le_left _ _
    linarith only [b]
  obtain ⟨X,line,live,cen,small⟩ := pass S R μ f unit mix zero (cost.trans price)
  exact test far hr short big two line (by linarith only [live,cen]) (by linarith only [cen]) small

theorem fixed (k : ℕ) (hk : 2 ≤ k) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → NeedsMixing S →
    (n:ℝ)^3 ≤ R → 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2) →
    (n:ℝ)^(252/1000:ℝ) ≤ volume S R → Level S ((n:ℝ)^e * R) k :=
  Rise.fixed step k hk he

theorem early : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (n:ℝ)^(11/100:ℝ) ≤ volume S ((n:ℝ)^(222/100:ℝ)) →
    diam S ≤ (n:ℝ)^5 :=
  EarlyCase.early_five EarlyCase.exclusion (ProfileCases.case26 step)

theorem large : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    √(n:ℝ) * log (n:ℝ)^2 ≤ volume S ((n:ℝ)^(7/2:ℝ)) →
    diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_room, ProfileCases.case47 step] with n hn finish
  intro S gen big
  apply finish gen
  refine le_trans ?_ big
  have sq : 1 ≤ log (n:ℝ)^2 := one_le_pow₀ (by linarith only [hn.long])
  apply le_trans _ (le_mul_of_one_le_right (sqrt_nonneg _) sq)
  rw [Real.sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

end Diameter250.Faster.Independent.FixedOpening
end
