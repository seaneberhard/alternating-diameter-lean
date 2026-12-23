import Reduction.Increase

/-!
# Charging mixed terms only once

The sparse-vector estimate controls the sum over the entire matrix, so
we remove this contribution before covering the remaining entries by
equality patterns. This allows different scales for the two estimates.
-/

noncomputable section
open Real Finset
namespace Babai.Alt
open Classical
variable {n p q h b k d : ℕ} {u : Tuples n q → ℝ}
  {F : Finset (Fin n)} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε α β a c l L : ℝ}

variable {P : Tuples n p} {τ M ξ : ℝ} {s : Shape q h}

def residual (ν : Law C) (M : ℝ) (u : Tuples n q → ℝ) (v : A n)
    (z : Tuples n q × Tuples n q) :=
  max 0 (|gram ν (shifted u v) z| - mixedTerm ν M u v z - mixedTerm ν M u v z.swap)

lemma residual_shape (_hs : Full s) (ν : Law C) (τ : ℝ) (hM : 0 < M)
    (u : Tuples n q → ℝ) (v : A n) :
    energy (fun y => residual ν M u v (pairAt s y)) ≤
      4 * (energy (signedTerm ν τ s u v) + energy (denseTerm (h:=h) ν τ M)
        + 0 + 0) := by
  let z := fun _ : Tuples n h => (0:ℝ)
  have ee : energy z = 0 := by simp [energy,z]
  rw [← ee]
  apply four_parts
  intro y
  rw [residual,abs_of_nonneg (le_max_left _ _)]
  have nn : 0 ≤ denseTerm ν τ M y := mul_nonneg
    (sum_nonneg fun i _ => ν.heavy_nn τ i y) (sq_nonneg _)
  unfold z
  exact max_le (by linarith only [nn,abs_nonneg (signedTerm ν τ s u v y)])
    (by linarith only [split_gram ν τ hM s u v y])

lemma residual_control (ν : Law C) (M : ℝ) (u : Tuples n q → ℝ) (v : A n) :
    energy (gram ν (shifted u v)) ≤
      4 * (energy (residual ν M u v) + 0
        + energy (mixedTerm ν M u v) + energy (mixedTerm ν M u v)) := by
  let f := mixedTerm ν M u v
  let z := fun _ : Tuples n q × Tuples n q => (0:ℝ)
  have ee : energy z = 0 := by simp [energy,z]
  rw [←ee]
  have e (w : Tuples n q × Tuples n q) :
      |gram ν (shifted u v) w| ≤ |residual ν M u v w| + z w + f w + f w.swap := by
    rw [abs_of_nonneg (show 0 ≤ residual ν M u v w from le_max_left _ _)]
    unfold residual z f
    linarith only [le_max_right (0:ℝ)
      (|gram ν (shifted u v) w| - mixedTerm ν M u v w - mixedTerm ν M u v w.swap)]
  exact (four_parts e).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (energy_on Prod.swap_injective f) _) (by norm_num))

lemma residual_piece (hk : k+2 ≤ n) (large : 2*k ≤ n) (le : d ≤ p) (cap : d+2*h ≤ k)
    (pk : p ≤ k) (pos : 1 ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hs : Full s) (hM : 0 < M) (ht : 0 ≤ τ)
    (tail : ν.Tail (Tuples n h) τ β) :
    μ.mean (fun v => bit (pin P F v) *
      energy (fun y => residual ν M u v (pairAt s y))) ≤
        pieceLoss n F.card p h d τ β M 0 := by
  have up := pin_upper (by omega) (by omega) P F (marginal hm hk pk)
    (precision_lt pos (by omega)).le
  have sc := signed_energy hk large le cap hm hu norm off F hs ν ht
  have zero : μ.mean (fun v => bit (pin P F v) * 0) ≤ (0:ℝ) := by simp [Law.const]
  refine (mean_four μ (fun v => bit (pin P F v)) _ _ _
    (fun _ => bit_pos _) (residual_shape hs ν τ hM u) sc zero).trans ?_
  have g := mul_le_mul up (dense_energy tail M) (energy_nonneg _)
    (mul_nonneg (by norm_num) (chargePins_nn _ _ _))
  unfold pieceLoss
  exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right g _) _) (by norm_num)

theorem residual_average (hk : k+2 ≤ n) (large : 2*k ≤ n)
    (pk : p ≤ k) (pos : 1 ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (F : Finset (Fin n)) (hM : 0 < M) (hc : 0 ≤ c)
    (tests : MatrixTests ν k p q F.card M 0 c) :
    μ.mean (fun v => bit (pin P F v)*energy (residual ν M u v)) ≤ countShapes q * c := by
  let g (z : Tuples n q × Tuples n q) (v : A n) :=
    bit (pin P F v)*residual ν M u v z ^ 2
  simp_rw [energy,mul_sum]
  rw [μ.linear_sum univ g]
  refine shape_sum _ (fun z => μ.lower _ _
    (fun _ _ => mul_nonneg (bit_pos _) (sq_nonneg _))) hc ?_
  intro h lo hi s hs
  obtain ⟨d,τ,β,le,cap,ht,tail,cost⟩ := tests h lo hi
  have w := (residual_piece hk large le cap pk pos hm hu norm off F hs hM ht tail).trans cost
  simp_rw [energy,mul_sum] at w
  rw [← μ.linear_sum univ (fun z => g (pairAt s z))]
  exact w

/-- The shape count is applied to c alone. -/
def SplitTests (ν : Law C) (k p q f : ℕ) (a : ℝ) : Prop :=
  ∃ (d : ℕ) (τ β M ξ c : ℝ), d ≤ p ∧ d+q ≤ k ∧ 0 ≤ τ ∧ 0 ≤ β ∧ 0 < M ∧ 0 ≤ c ∧
    ν.Tail (Tuples n q) τ β ∧ spikeLoss n f p d M τ β ≤ ξ ∧
    MatrixTests ν k p q f M 0 c ∧
    2*chargePins n f p * (4*(countShapes q * c+2*ξ)) ≤ a^2

theorem split_covariance (hk : k+2 ≤ n) (large : 2*k ≤ n) (pk : p ≤ k) (pos : 1 ≤ k)
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (hu : Harmonic u) (off : Avoids P u) (F : Finset (Fin n))
    (hh : C.Nonempty) (ha : 0 ≤ a)
    (tests : SplitTests (Law.uniform hh) k p q F.card a) :
    Cost μ (pin P F) C (shifted u) (a * energy u) := by
  obtain ⟨w,hw,ow,nw,eq⟩ := normalize hu off
  obtain ⟨d,τ,β,M,ξ,c,le,cap,ht,hb,hM,hc,tail,spike,pattern,price⟩ := tests
  have sparse := (sparse_mixed hk large le cap pk pos hm F ow nw tail hb ht hM).trans spike
  have small := residual_average hk large pk pos hm hw nw ow F hM hc pattern
  have avg := mean_four μ (fun v => bit (pin P F v)) _ _ _
    (fun _ => bit_pos _) (residual_control _ M w) small sparse
  rw [mul_zero,add_zero] at avg
  have prob := pin_upper (by omega) (by omega) P F (marginal hm hk pk)
    (precision_lt pos (by omega)).le
  have cost := (Cost.of_gram hh prob ha price avg).scale (√(energy u))
  rw [Real.sq_sqrt (energy_nonneg _)] at cost
  have e : shifted u (G:=A n) =
      fun v x y => √(energy u) * shifted w v x y := by
    funext v x y
    exact congrFun eq _
  rw [e]
  exact cost

end Babai.Alt
end
