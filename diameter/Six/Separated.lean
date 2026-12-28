import Six.OpeningData

/-! The movement threshold on differences of the routed words. -/
noncomputable section
open Real Filter Equiv Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceFinal CostBounds
variable {n k : ℕ} {S : Finset (A n)} {z : Vector n k} {V : Law (A n)} {g : A n}

/-- In the fixed-letter exit the actual target words need only be cheap in
displacement. No bound on their ordinary word lengths enters this estimate. -/
def Many (z : Vector n k) (u d : ℝ) : Prop :=
  ∃ W : Finset (A n), exp ((n:ℝ)^u) ≤ (W.card:ℝ) ∧
    ∀ g ∈ W, D z g ≤ (n:ℝ)^(d+0.00005)

theorem displacement_pos {x σ y u r e d l w : ℝ}
    (valid : CostRoute.Valid e d l u w) (limits : Limits x y u r e)
    (lower : 0.71865 ≤ σ) :
    0 ≤ displacement σ (fee r) u w := by
  have wpos : 0 < w := by linarith only [valid.weight_low, valid.d_low, valid.weight]
  have up : 0 < u := by linarith only [limits.target]
  unfold displacement fee
  split <;> linarith only [mul_pos up wpos, lower, limits.rho_high]

theorem separates (hn : Room n) (seed : SeedData S V g z)
    {d : ℝ} (cheap : d < 2.52)
    {W : Finset (A n)} (step : ∀ a ∈ W, D z a ≤ (n:ℝ)^(d+0.00005)) :
    ∀ a ∈ W, ∀ b ∈ W, a ≠ b → (n:ℝ)/5 ≤ (↑(b⁻¹*a).val.support.card : ℝ) := by
  intro a ha b hb ne
  have two : 2 ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log (n:ℝ) by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have small : D z (b⁻¹*a) ≤ (n:ℝ) ^ (2.58:ℝ) := by
    apply (D_mul z _ _).trans
    rw [D_inv]
    apply le_trans (add_le_add (step b hb) (step a ha))
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right two (rpow_pos_of_pos hn.pos _).le).trans
      (hn.power (by linarith only [cheap]))
  have move := seed.moves (b⁻¹*a) (fun h => ne (inv_mul_eq_one.mp h).symm) small
  have lift : (n:ℝ) < 4 * (↑(b⁻¹*a).val.support.card : ℝ) := by exact_mod_cast move
  linarith only [lift,Nat.cast_nonneg (α := ℝ) n]
end Six.OnAlt
