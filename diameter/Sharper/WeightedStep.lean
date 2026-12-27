import WeightedBase
import WeightedLower
import FlexRows

/-!
Weighted resampling in the variable-exponent row argument.
The atom bound and the separation of distinct supporting words enter
only through the Haar lower bound. The nested-set comparison and the
exceptional-row estimate have the same constants as in FlexRows.
-/

noncomputable section
open Real Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Diameter250.Faster.Independent.WeightedStep
open RandomPrefix Exceptional WeightedBase

variable {n k p u : ℕ} {B : Finset (A n)} {μ : Babai.Law B}
  {b : Law (A n)} {m η a : ℝ}

/-- The number of exceptional ordered prefixes for a weighted source law. -/
theorem few_power (hn : 16 ≤ n) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (hk : 2 ≤ k) (kn : k+2 ≤ n) (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (low : a+4 ≤ 9*(k:ℝ))
    (price : 2*(a+5) ≤ ((k:ℝ)-1)*η) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-η)) :
    ((bad b μ u p).card : ℝ) ≤ 84 * (n:ℝ)^(3-a) * Fintype.card (Tuples n p) := by
  have np : 0 < n := by omega
  have range : Nest.Range n k p u (k-1) := ⟨hn, kn, hp, pu, by omega, by omega⟩
  have rate := NestedTest.rate_bound np hk ratio low (by rwa [mul_comm η])
  have comp := fun x y => (NestedTest.comparison (WeightedLetters.sample b)
    (fun c => (relative c).val) range mix x y).trans rate
  have haar := fun P (hP : P ∈ layer (Fin n) p) =>
    WeightedLower.lower b (by omega) matching bound moving P ((layer_mem.mp hP).le.trans pu.le)
  have base := exceptional_count np (show p ≤ n by omega) comp haar
  have eq : 42 * (n:ℝ)^3 * (2*(n:ℝ)^(-a)) = 84 * (n:ℝ)^(3-a) := by
    rw [sub_eq_add_neg, rpow_add (Nat.cast_pos.mpr np), rpow_ofNat]
    ring
  rw [eq] at base
  exact base

/-- Pass from any exceptional-prefix count to the gap estimate. -/
theorem of_count {D d e : ℝ} (hn : 0 < n) (half : 2*p ≤ n) (hD : 0 ≤ D)
    (count : ((bad b μ u p).card : ℝ) ≤ D * Fintype.card (Tuples n p))
    (hd : 0 ≤ d) (rows : Rows b μ u p d e) :
    min (1/448) ((1-4*D)*d) ≤ e := by
  apply GapChain.either_row hd hD
  rcases rows with h | ⟨E,hE,iE,W,σ,U,x,eig,ne,prev,ang⟩
  · exact Or.inl h
  right
  have r := RowGap.exceptional_step (bad b μ u p) W.mass_nonneg W.sum_mass
    eig ne hd prev (fun z hz nz => BallRows.defect hn
      (by rw [underlying_card]; exact half)
      (fun fail => hz (mem_filter.mpr ⟨mem_univ _,fail⟩)) (ang z nz)) count
  rwa [sub_sub_cancel] at r

/-- The cost is summable over all levels below n when a > 4. -/
theorem step_power (hn : 16 ≤ n) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (hk : 2 ≤ k) (kn : k+2 ≤ n) (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (low : a+4 ≤ 9*(k:ℝ))
    (price : 2*(a+5) ≤ ((k:ℝ)-1)*η) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-η))
    {d e : ℝ} (hd : 0 ≤ d) (rows : Rows b μ u p d e) :
    min (1/448) ((1-4*(84 * (n:ℝ)^(3-a)))*d) ≤ e :=
  of_count (by omega) (by omega) (by positivity)
    (few_power hn third matching bound moving hk kn mix hp pu low price ratio) hd rows

end Diameter250.Faster.Independent.WeightedStep
end
