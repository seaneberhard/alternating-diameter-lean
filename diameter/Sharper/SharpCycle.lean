import Improved.Factor

noncomputable section
open Real Equiv Equiv.Perm GroupDiameter Finset
namespace Diameter250.Faster.Independent.SharpClimb
open Diameter250.Fast
variable {n t h v j ℓ k : ℕ} {ν : Law (Perm (Fin n))}

/-- Cost before shortening.  No smallness condition is put on j/t here. -/
lemma cycle_price (pd : PositiveDefinite ν) (mixes : fixedTuples t (ν^9999999) ≤ 2)
    (np : 0 < (n:ℝ)) (one : 1 ≤ j) (small : j ≤ h)
    (inside : t+j ≤ n) (room : 10000000*h ≤ t+j) :
    fixedTuples (t+j) (ν^10000000) ≤
      10000000 * (1+2*(4 * (n:ℝ)^2 * (h+1:ℝ)^((n:ℝ)^(2*(j:ℝ)/h:ℝ)) * (h+1:ℝ)^(2*h.sqrt))) := by
  let θ := (n:ℝ)^(2*(j:ℝ)/h:ℝ)
  have p := rpow_pos_of_pos np (2*(j:ℝ)/h)
  let e : Fin h ↪ Fin (t+j) := Fin.castLEEmb (by omega)
  let P := unif (Perm (Fin h))
  have square (c : ℕ) :
      ((n:ℝ)^(1+(c:ℝ)*j/h))^2 = (n:ℝ)^2 * θ^c := by
    simp only [θ, ← Real.rpow_natCast,← Real.rpow_mul np.le,← Real.rpow_add np]
    congr 1
    push_cast
    ring
  have moment : P.ex (fun τ => θ^τ.numCycles) ≤ (h+1:ℝ)^θ := by
    simpa only [Fintype.card_fin] using ex_pow_numCycles_le (α:=Fin h) p.le
  have cap (τ : Perm (Fin h)) : twistedTrace (ν^9999999) (viaEmbeddingHom e τ)^2 ≤
      4 * (n:ℝ)^2 * θ^τ.numCycles := by
    have u := twistedTrace_le_numCycles (pd.pow 9999999) inside one small e τ
    apply (pow_le_pow_left₀ (twistedTrace_nonneg _) (u.trans
      (mul_le_mul_of_nonneg_left mixes (by positivity))) 2).trans
    rw [mul_pow,square]
    exact le_of_eq (by ring)
  apply (Parts.compare pd e (by decide) room).trans
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add (le_refl 1)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (P.ex_mono cap).trans
  rw [Law.ex_const_mul]
  exact mul_le_mul_of_nonneg_left moment (by positivity)


end Diameter250.Faster.Independent.SharpClimb
