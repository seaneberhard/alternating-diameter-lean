import Reduction.ReadPool
import Reduction.ReadPlainQuery

/-! The four-column estimate for a law supported on arbitrary permutations.
We use the same grid and the conditional second moment from ReadPool. -/

noncomputable section
open Real Finset
namespace Babai.Alt.Reading.Plain.ReadPool
open Slot

variable {a n k : ℕ}
variable {B : Finset (Perms n)} {μ : Law B} [NeZero n]

/-- Each term may have different additional inputs and a different
uniform bound. Repeated letters of the sample are allowed. -/
lemma light_rows_exact {ι : Type} (U : Finset ι) (G : ι → Test n a)
    (T : ι → Finset (Fin n)) (L : ι → ℝ)
    (uses : ∀ i ∈ U, Uses (G i) (T i)) (extra : ∀ i ∈ U, (T i).card ≤ 4)
    (bounds : ∀ i ∈ U, ∀ P v, |G i P v| ≤ L i)
    (budget : ∑ i ∈ U, L i ≤ (n:ℝ)^10)
    (law : μ.Mixes (Tuples n k) (precision n k)) (hn : k+2 ≤ n)
    (D : Finset (Fin a)) (hd : D.card + 4 ≤ k) (P : Listing n a) :
    |(flat (Listing n a)).mean (fun Q =>
      Plain.gap μ (fun x v => ∑ i ∈ U, G i x v) (splice D P Q))| ≤
      precision n k * (n:ℝ)^10 := by
  have eq (x : Listing n a) :
      Plain.gap μ (fun y v => ∑ i ∈ U, G i y v) x = ∑ i ∈ U, Plain.gap μ (G i) x := by
    unfold Plain.gap
    rw [μ.linear_sum U (fun i g => G i x g),
      (randomPerm n).linear_sum U (fun i v => G i x v),sum_sub_distrib]
  have ep : 0 ≤ precision n k := by unfold precision; positivity
  simp_rw [eq]
  rw [Law.linear_sum _ U (fun i Q => Plain.gap μ (G i) (splice D P Q))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ U, precision n k * L i := by
      apply sum_le_sum
      intro i hi
      simp only [Plain.gap,Law.mean_sub]
      rw [Law.swap _ μ,Law.swap _ (randomPerm n)]
      have size : (D.image P ∪ T i).card ≤ k :=
        (card_union_le _ _).trans ((Nat.add_le_add card_image_le (extra i hi)).trans hd)
      exact Plain.query_error_sharp law hn size ((uses i hi).query D P) ep
        (fun v => abs_cap _ (fun x _ => bounds i hi (splice D P x) v))
    _ ≤ _ := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left budget ep

lemma light_rows {ι : Type} (U : Finset ι) (G : ι → Test n a)
    (T : ι → Finset (Fin n)) (L : ι → ℝ)
    (uses : ∀ i ∈ U, Uses (G i) (T i)) (extra : ∀ i ∈ U, (T i).card ≤ 4)
    (bounds : ∀ i ∈ U, ∀ P v, |G i P v| ≤ L i)
    (budget : ∑ i ∈ U, L i ≤ (n:ℝ)^10)
    (law : μ.Mixes (Tuples n k) (precision n k)) (hn : k+2 ≤ n)
    (D : Finset (Fin a)) (hd : D.card + 4 ≤ k) (P : Listing n a) :
    |(flat (Listing n a)).mean (fun Q =>
      Plain.gap μ (fun x v => ∑ i ∈ U, G i x v) (splice D P Q))| ≤
      precision n k * (2*(n:ℝ)^10) := by
  refine (light_rows_exact U G T L uses extra bounds budget law hn D hd P).trans ?_
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by norm_num))
    (by unfold precision; positivity)

/-- The complete shared-pool estimate, for the four-column grid and
the permutation laws and tests of the diameter proof. -/
theorem four_column_pool {ι : Type} (U : Finset ι) (G : ι → Test n a)
    (T : ι → Finset (Fin n)) (L : ι → ℝ)
    (uses : ∀ i ∈ U, Uses (G i) (T i)) (extra : ∀ i ∈ U, (T i).card ≤ 4)
    (bounds : ∀ i ∈ U, ∀ P v, |G i P v| ≤ L i)
    (budget : ∑ i ∈ U, L i ≤ (n:ℝ)^10)
    (law : μ.Mixes (Tuples n k) (precision n k)) (hn : k+2 ≤ n)
    (hk : 10000 ≤ k) (ha : 100000*a ≤ 100001*k) :
    let F : Test n a := fun P v => ∑ i ∈ U, G i P v
    (flat (Grid (Fin n) a 4)).mean (fun Q =>
      ((flat (Pick a 4)).mean (fun I => Plain.gap μ F (view I Q)))^2) ≤
    ((n:ℝ)^(6*k))⁻¹ + 2*exp (-(69/100 : ℝ)*k) *
      (cost2 F μ id + cost2 F (randomPerm n) id) := by
  intro F
  let M := 2*(cost2 F μ id + cost2 F (randomPerm n) id)
  have upper : (flat (Listing n a)).mean (fun P => (Plain.gap μ F P)^2) ≤ M := by
    unfold M Plain.gap cost2
    rw [mul_add,←Law.scale,←Law.scale,←Law.mean_add]
    apply Law.mono
    intro P _
    simp only [id]
    linarith only [square μ (F P),square (randomPerm n) (F P),
      sq_nonneg (μ.mean (F P)+(randomPerm n).mean (F P))]
  have mpos : 0 ≤ M :=
    ((flat (Listing n a)).lower _ 0 (fun P _ => sq_nonneg (Plain.gap μ F P))).trans upper
  let ν := flat (Pick a 4)
  rw [Babai.Alt.Reading.ReadPool.pool_square (Plain.gap μ F)]
  apply ν.cap
  intro I _
  have h := mul_le_mul_of_nonneg_left (Babai.Alt.Reading.ReadPool.four_tail hk ha I) mpos
  rw [show 2*exp (-(69/100 : ℝ)*k) * (cost2 F μ id + cost2 F (randomPerm n) id)
      = M*exp (-(69/100 : ℝ)*k) by unfold M; ring]
  apply le_trans _ (add_le_add_right h _)
  rw [Law.prob,←ν.scale,←ν.const (((n:ℝ)^(6*k))⁻¹),←ν.mean_add]
  apply ν.mono
  intro J _
  by_cases g : k-3 ≤ (shared I J).card
  · rw [bit_yes g,mul_one,← Babai.Alt.Reading.ReadPool.joint_square I J (Plain.gap μ F)]
    exact (joint_upper I J upper).trans (le_add_of_nonneg_left (by positivity))
  rw [bit_no g,mul_zero,add_zero]
  apply Law.cap
  intro P _
  have low := light_rows U G T L uses extra bounds budget law hn (shared I J) (by omega) P
  have b := pow_le_pow_left₀ (abs_nonneg _) low 2
  rw [sq_abs] at b
  exact b.trans (Babai.Alt.Reading.ReadPool.light_rate hk hn)

end Babai.Alt.Reading.Plain.ReadPool
end


