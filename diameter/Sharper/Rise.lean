import RatePower
import OpenCore

/-! Fixed-degree induction in the opening argument.  A uniform gap at each
successor degree supplies `Step p` after amplification.  Apply `fixed` at
the desired opening degree, for example 8000, with any fixed positive
exponent left in the radius budget.  Each induction step uses half the
available exponent for the preceding law. -/

noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.Rise
open Diameter250.Faster.Independent.Core

/-- The gap parameter may depend on p but is uniform in n, S and the radii. -/
def Step (p : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R r : ℝ},
    NeedsMixing S → 0 ≤ R → 0 ≤ r →
    2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2) →
    (n:ℝ)^(252/1000:ℝ) ≤ volume S R → Level S r p →
    Level S ((⌈11*(↑(p+1:ℕ):ℝ)*log (n:ℝ)/δ⌉₊:ℝ)*(R+r)) (p+1)

/-- The pair bound from Quarter, whose local lemma there is private. -/
theorem pair_level {n : ℕ} {S : Finset (A n)} (hn : Room n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    Level S (180*(n:ℝ)^3 * log (n:ℝ)^2) 2 := by
  have lp : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have p := hn.pos
  have rep : (repetitions n 2:ℝ) ≤ 45*log (n:ℝ) := by
    have a : (repetitions n 2:ℝ) < 22*(↑(2:ℕ):ℝ)*log (n:ℝ)+1 :=
      Nat.ceil_lt_add_one (by positivity)
    push_cast at a
    linarith only [lp,a]
  have ord : 2*log (Fintype.card (A n):ℝ)+2 ≤ 4*n*log (n:ℝ) := by
    linarith only [order_log n,one_le_mul_of_one_le_of_one_le hn.one.le lp]
  have law := law_of_transport (by have := hn.size; omega)
    (by positivity) (fixed_transport gen 2)
  apply law.radius
  unfold Babai.mixRadius
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ord (by positivity : 0 ≤ (n:ℝ)^2))
    (Nat.cast_nonneg (repetitions n 2))).trans
  apply (mul_le_mul_of_nonneg_right rep (by positivity)).trans
  exact le_of_eq (by ring)

/-- Obtain each fixed level at arbitrarily small polynomial overhead.
Only finitely many eventual bounds are combined for any given k. -/
theorem fixed (step : ∀ p : ℕ, 2 ≤ p → Step p) (k : ℕ) (hk : 2 ≤ k)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {R : ℝ},
      Subgroup.closure (S : Set (A n)) = ⊤ → NeedsMixing S → (n:ℝ)^3 ≤ R →
      2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2) →
      (n:ℝ)^(252/1000:ℝ) ≤ volume S R → Level S ((n:ℝ)^e * R) k := by
  revert e
  induction k, hk using Nat.le_induction with
  | base =>
    intro e he
    filter_upwards [eventually_room, RatePower.pair_radius he] with n hn price
    intro S R gen _ low _ _
    exact (pair_level hn gen).radius (price low)
  | succ p hp ih =>
    intro e he
    obtain ⟨δ, pos, advance⟩ := step p hp
    filter_upwards [@ih (e/2) (half_pos he), advance, RatePower.power_radius p pos he]
      with n prev nextLevel price
    intro S R gen hard low high vol
    have hR : 0 ≤ R := le_trans (by positivity) low
    have hr : 0 ≤ (n:ℝ)^(e/2) * R := by positivity
    have law := prev gen hard low high vol
    exact (nextLevel hard hR hr high vol law).radius (price hR le_rfl)

end Diameter250.Faster.Independent.Rise
end
