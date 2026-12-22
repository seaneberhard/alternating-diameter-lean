import Reduction.DirectJoint
import Reduction.ReadSplit

/-! Joint containment for two independent auxiliary permutations in §10. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading
open Direct
open Overlap

variable {n k i j : ℕ} {B : Finset (A n)} {μ : Law B}

private lemma relative_product {a b x y e : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) (he' : e ≤ 1)
    (ha : |a-x| ≤ e*x) (hb : |b-y| ≤ e*y) :
    |a*b-x*y| ≤ 3*e*(x*y) := by
  have hby : |b| ≤ 2*y := by
    calc
      |b| = |b-y+y| := by rw [sub_add_cancel]
      _ ≤ |b-y|+|y| := abs_add_le _ _
      _ ≤ e*y+y := add_le_add hb (abs_of_nonneg hy).le
      _ ≤ 2*y := by linarith only [mul_le_mul_of_nonneg_right he' hy]
  calc
    _ = |(a-x)*b+x*(b-y)| := by congr 1; ring
    _ ≤ |(a-x)*b|+|x*(b-y)| := abs_add_le _ _
    _ ≤ (e*x)*(2*y)+x*(e*y) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hx]
      exact add_le_add (mul_le_mul ha hby (abs_nonneg _) (mul_nonneg he hx))
        (mul_le_mul_of_nonneg_left hb hx)
    _ = _ := by ring

/-- Use the paper's exact prefix scale before charging any additional factors. -/
theorem positive_joint (hk : k+2 ≤ n) (large : 2*k ≤ n) (hk₁ : 1 ≤ k)
    (hi : 2*i ≤ k) (hj : 2*j ≤ k) (hm : μ.Mixes (Tuples n k) (precision n k))
    (F : Finset (Fin n)) (hf : (n:ℝ)^(47/100:ℝ) ≤ F.card)
    (P : Tuples n (i+j)) (w : A n) :
    let M := (((F.card:ℝ)/n)^(i+j))^2 * (n:ℝ)^((53/100:ℝ)*↑(i+j))
    ∃ (D : Fin (i+j) → Finset (Fin n)) (K : Finset (Fin (i+j)) → ℝ),
      (∀ a, D a ⊆ labels (w⁻¹ • P)) ∧ Positive K ∧ (∀ I, |K I| ≤ M) ∧
      ∀ v, |(μ.independent μ).prob (fun t => jointEvent P F t v ∧ jointEvent P F t w) -
        K (meets P D v)| ≤ 3*precision n k*M := by
  intro M
  obtain ⟨D,m₁,m₂,hD,hlen,posK,hits⟩ := split_meets_positive i j P w
    (show F.card ≤ n by simpa using F.card_le_univ) (by omega)
  let K := fun I => blockK n F.card i (m₁ I) * blockK n F.card j (m₂ I)
  have hn : 1 ≤ n := by omega
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : 0 ≤ precision n k := by unfold precision; positivity
  have bound (I) : K I ≤ M := by
    obtain ⟨ha,hb⟩ := hlen I
    refine (mul_le_mul (block_exact_size hn ha F hf) (block_exact_size hn hb F hf)
      (blockK_nonneg _ _ _ _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hn',
      show 2*i + 2*j = (i+j)*2 by omega, pow_mul, ← mul_add, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.add_le_add ha hb)) (by norm_num)))
      (sq_nonneg _)
  refine ⟨D,K,hD,posK,?_,?_⟩
  · intro I
    have pos : 0 ≤ K I := mul_nonneg (blockK_nonneg _ _ _ _) (blockK_nonneg _ _ _ _)
    rw [abs_of_nonneg pos]
    exact bound I
  intro v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bound (meets P D v)) (by positivity))
  unfold K
  rw [joint_factor, (hits v).1, (hits v).2]
  exact relative_product (blockK_nonneg _ _ _ _) (blockK_nonneg _ _ _ _) he
    (precision_lt hk₁ (by omega)).le
    (block_kernel hk large hi he hm F (cut i j P).1 v w)
    (block_kernel hk large hj he hm F (cut i j P).2 v w)

end Babai.Alt.Reading
end
