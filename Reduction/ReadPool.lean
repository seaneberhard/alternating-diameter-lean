import Reduction.Selection

/-! The four-column pool in §3. The shared rows are selected by
coincident indices, even when unrelated array entries coincide. -/

noncomputable section
open Real Finset
namespace Babai.Alt.Reading.ReadPool
open Slot

variable {a b n k : ℕ} {X : Type} [Fintype X] [Nonempty X]

/-- The second exchange, after joint_view, resamples the unshared rows
of the first list too. -/
theorem joint_square (I J : Pick a b) (f : (Fin a → X) → ℝ) :
    (flat (Grid X a b)).mean (fun Q => f (view I Q) * f (view J Q)) =
      (flat (Fin a → X)).mean (fun P =>
        ((flat (Fin a → X)).mean (fun x => f (splice (shared I J) P x)))^2) := by
  let D := shared I J
  let μ := flat (Fin a → X)
  let m (P : Fin a → X) := μ.mean (fun x => f (splice D P x))
  let v (u : (Fin a → X) × (Fin a → X)) :=
    (splice D u.1 u.2, splice D u.2 u.1)
  have inv : Function.Involutive v := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ D <;> simp [v,splice,h]
  have keep (P x : Fin a → X) : m (splice D P x) = m P := by
    unfold m
    apply Law.congr
    intro y _
    have h : splice D (splice D P x) y = splice D P y := by
      funext i
      by_cases h : i ∈ D <;> simp [splice,h]
    rw [h]
  rw [joint_view]
  change (flat (Grid X a b)).mean (fun Q => f (view I Q) * m (view I Q)) = _
  rw [marginal_view I (fun P => f P * m P)]
  have e := flat_pair v inv.injective (fun P _ => m P * f P)
  change μ.mean (fun P => μ.mean (fun x => m (splice D P x) * f (splice D P x))) =
    μ.mean (fun P => μ.mean (fun _ => m P * f P)) at e
  simp_rw [keep,Law.scale,Law.const] at e
  change μ.mean (fun P => f P * m P) = μ.mean (fun P => (m P)^2)
  simp_rw [sq,mul_comm (f _) (m _)]
  exact e.symm

theorem pool_square (f : (Fin a → X) → ℝ) :
    (flat (Grid X a 4)).mean (fun Q =>
      ((flat (Pick a 4)).mean (fun I => f (view I Q)))^2) =
    (flat (Pick a 4)).mean (fun I => (flat (Pick a 4)).mean (fun J =>
      (flat (Fin a → X)).mean (fun P =>
        ((flat (Fin a → X)).mean (fun x => f (splice (shared I J) P x)))^2))) := by
  simp_rw [sq_mean (flat (Pick a 4))]
  rw [Law.swap]
  apply Law.congr
  intro I _
  rw [Law.swap]
  exact Law.congr _ (fun J _ => joint_square I J f)

/-- Numerical overlap bound at the paper's stride. -/
theorem four_tail (hk : 10000 ≤ k) (ha : 100000*a ≤ 100001*k)
    (I : Pick a 4) :
    (flat (Pick a 4)).prob (fun J => k-3 ≤ (shared I J).card) ≤
      exp (-(69/100 : ℝ)*k) := by
  have lb : (355:ℝ)/513 ≤ log 2 := by
    have e := Real.log_le_sub_one_of_pos (show 0 < (512:ℝ)/513 by norm_num)
    rw [show (512:ℝ)/513 = ((513:ℝ)/512)⁻¹ by norm_num,Real.log_inv] at e
    have h := Real.log_le_log (show 0 < ((513:ℝ)/512)^355 by positivity)
      (show ((513:ℝ)/512)^355 ≤ 2 by
        rw [div_pow,div_le_iff₀ (by positivity)]
        exact_mod_cast (by decide : (513:ℕ)^355 ≤ 2*512^355))
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [e,h]
  have ka : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have aa : 100000*(a:ℝ) ≤ 100001*k := by exact_mod_cast ha
  have d : 0 ≤ 2*((k:ℝ)-3)-a := by linarith only [aa,ka]
  refine (overlap_tail I (k-3)).trans ?_
  rw [show ((4:ℕ):ℝ) = 2^2 by norm_num,← pow_mul,
    ← Real.log_le_log_iff (by positivity) (exp_pos _), Real.log_mul (by positivity)
      (by positivity), Real.log_inv, Real.log_pow, Real.log_pow, Real.log_exp,
    Nat.cast_mul,Nat.cast_sub (by omega : 3 ≤ k)]
  norm_num
  linarith only [aa,ka,mul_le_mul_of_nonneg_left lb d]

variable {B : Finset (A n)} {μ : Law B} [NeZero n]

/-- Each term may have different additional inputs and a different
uniform bound. Repeated letters of the sample are allowed. -/
lemma light_rows {ι : Type} (U : Finset ι) (G : ι → Test n a)
    (T : ι → Finset (Fin n)) (L : ι → ℝ)
    (uses : ∀ i ∈ U, Uses (G i) (T i)) (extra : ∀ i ∈ U, (T i).card ≤ 4)
    (bounds : ∀ i ∈ U, ∀ P v, |G i P v| ≤ L i)
    (budget : ∑ i ∈ U, L i ≤ (n:ℝ)^10)
    (law : μ.Mixes (Tuples n k) (precision n k)) (hn : k+2 ≤ n)
    (D : Finset (Fin a)) (hd : D.card + 4 ≤ k) (P : Listing n a) :
    |(flat (Listing n a)).mean (fun Q =>
      gap μ (fun x v => ∑ i ∈ U, G i x v) (splice D P Q))| ≤
      precision n k * (2*(n:ℝ)^10) := by
  have eq (x : Listing n a) :
      gap μ (fun y v => ∑ i ∈ U, G i y v) x = ∑ i ∈ U, gap μ (G i) x := by
    unfold gap
    rw [μ.linear_sum U (fun i g => G i x g.val),
      (randomPerm n).linear_sum U (fun i v => G i x v),sum_sub_distrib]
  have ep : 0 ≤ precision n k := by unfold precision; positivity
  simp_rw [eq]
  rw [Law.linear_sum _ U (fun i Q => gap μ (G i) (splice D P Q))]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ U, precision n k * (2*L i) := by
      apply sum_le_sum
      intro i hi
      simp only [gap,Law.mean_sub]
      rw [Law.swap _ μ,Law.swap _ (randomPerm n)]
      have size : (D.image P ∪ T i).card ≤ k :=
        (card_union_le _ _).trans ((Nat.add_le_add card_image_le (extra i hi)).trans hd)
      exact query_error law hn size ((uses i hi).query D P) ep
        (fun v => abs_cap _ (fun x _ => bounds i hi (splice D P x) v))
    _ ≤ _ := by
      rw [←mul_sum,←mul_sum]
      gcongr

omit [NeZero n] in
lemma light_rate (hk : 10000 ≤ k) (hn : k+2 ≤ n) :
    (precision n k * (2*(n:ℝ)^10))^2 ≤ ((n:ℝ)^(6*k))⁻¹ := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have pos : (0:ℝ) < n := by linarith
  have l : precision n k * (2*(n:ℝ)^10) ≤ ((n:ℝ)^(3*k))⁻¹ := by
    rw [precision,← div_eq_inv_mul,div_le_iff₀ (by positivity),
      ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (n:ℝ)*n^10*n^(3*k) := by gcongr
      _ = (n:ℝ)^(1+10+3*k) := by rw [pow_add,pow_add,pow_one]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  have e := pow_le_pow_left₀ (by unfold precision; positivity) l 2
  rwa [inv_pow,← pow_mul,show 3*k*2 = 6*k by omega] at e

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
      ((flat (Pick a 4)).mean (fun I => gap μ F (view I Q)))^2) ≤
    ((n:ℝ)^(6*k))⁻¹ + 2*exp (-(69/100 : ℝ)*k) *
      (cost2 F μ Subtype.val + cost2 F (randomPerm n) id) := by
  intro F
  let M := 2*(cost2 F μ Subtype.val + cost2 F (randomPerm n) id)
  have upper : (flat (Listing n a)).mean (fun P => (gap μ F P)^2) ≤ M := by
    unfold M gap cost2
    rw [mul_add,←Law.scale,←Law.scale,←Law.mean_add]
    apply Law.mono
    intro P _
    simp only [id]
    linarith only [square μ (fun g => F P g.val),square (randomPerm n) (F P),
      sq_nonneg (μ.mean (fun g => F P g.val)+(randomPerm n).mean (F P))]
  have mpos : 0 ≤ M :=
    ((flat (Listing n a)).lower _ 0 (fun P _ => sq_nonneg (gap μ F P))).trans upper
  let ν := flat (Pick a 4)
  let τ := flat (Grid (Fin n) a 4)
  simp_rw [sq_mean (flat (Pick a 4))]
  rw [τ.swap ν]
  apply ν.cap
  intro I _
  rw [τ.swap ν]
  have h := mul_le_mul_of_nonneg_left (four_tail hk ha I) mpos
  rw [show 2*exp (-(69/100 : ℝ)*k) * (cost2 F μ Subtype.val + cost2 F (randomPerm n) id)
      = M*exp (-(69/100 : ℝ)*k) by unfold M; ring]
  apply le_trans _ (add_le_add_right h _)
  rw [Law.prob,←ν.scale,←ν.const (((n:ℝ)^(6*k))⁻¹),←ν.mean_add]
  apply ν.mono
  intro J _
  by_cases g : k-3 ≤ (shared I J).card
  · rw [bit_yes g,mul_one]
    exact (joint_upper I J upper).trans (le_add_of_nonneg_left (by positivity))
  rw [bit_no g,mul_zero,add_zero,joint_square]
  apply Law.cap
  intro P _
  have low := light_rows U G T L uses extra bounds budget law hn (shared I J) (by omega) P
  have b := pow_le_pow_left₀ (abs_nonneg _) low 2
  rw [sq_abs] at b
  exact b.trans (light_rate hk hn)

end Babai.Alt.Reading.ReadPool
end
