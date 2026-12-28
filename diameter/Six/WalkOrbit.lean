import Six.WalkList
import Six.WalkCard
import Six.WalkKernel

/-! The list estimate of paper.tex lines 1815–1835 for an actual finite
group action. The powers below are independent products of the given law. -/

noncomputable section
namespace Six.WalkOrbit

open Finset Real Six.WalkEntropy Six.WalkList Six.WalkKernel Six.WalkCondition

variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X] [MulAction G X]

/-- The distribution of the product of m independent words. -/
def power (μ : G → ℝ) : ℕ → G → ℝ
  | 0 => oneLaw G
  | m+1 => mix μ (power μ m)

theorem power_law {μ : G → ℝ} (hμ : IsLaw μ) (m : ℕ) : IsLaw (power μ m) := by
  induction m with
  | zero => exact oneLaw_law G
  | succ _ h => exact mix_law hμ h

/-- Joint law of uniform input in S and its translate. -/
def joint (S : Finset X) (μ : G → ℝ) (x : S) (y : X) : ℝ :=
  (Fintype.card S : ℝ)⁻¹ * row μ x.val y

/-- The list of points of S which can be reached from y by one element of B. -/
def images (S : Finset X) (B : Finset G) (y : X) : Finset S :=
  univ.filter (fun x : S => ∃ g ∈ B, g • y = x.val)

omit [DecidableEq G] in
theorem joint_row (S : Finset X) {μ : G → ℝ} (hμ : IsLaw μ) (x : S) :
    ∑ y, joint S μ x y = (Fintype.card S : ℝ)⁻¹ := by
  simp only [joint, ← Finset.mul_sum, (row_law hμ x.val).2, mul_one]

omit [DecidableEq G] in
theorem joint_step (S : Finset X) (w μ : G → ℝ) :
    joint S (mix w μ) = step (joint S μ) (row w) := by
  funext x y
  simp only [joint, WalkKernel.row_mix, step, Finset.mul_sum, mul_assoc]

theorem joint_start (S : Finset X) [Nonempty S] :
    H (marginal (joint S (oneLaw G))) = log (Fintype.card S) := by
  have hpt (x : S) :
      marginal (joint S (oneLaw G)) x.val = (Fintype.card S : ℝ)⁻¹ := by
    simp [marginal, joint, row_one]
  have hs := marginal_sum (joint_row S (oneLaw_law G))
  unfold H
  calc
    _ = -∑ y, marginal (joint S (oneLaw G)) y * log ((Fintype.card S : ℝ)⁻¹) := by
      congr 1
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ S
      · have h := hpt ⟨y,hy⟩
        change marginal (joint S (oneLaw G)) y = _ at h
        rw [h]
      · have h : marginal (joint S (oneLaw G)) y = 0 := by
          refine sum_eq_zero (fun x _ => ?_)
          have hn : x.val ≠ y := fun he => hy (he ▸ x.property)
          simp [joint, row_one, hn]
        rw [h, zero_mul, zero_mul]
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul, log_inv, neg_neg]

/-- A short word gives a successful list decoding for every starting point. -/
theorem success_lower (S : Finset X) [Nonempty S] {B : Finset G}
    (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ) :
    retained B μ ≤ success (joint S μ) (images S B) := by
  have hc : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp (x : S) :
      retained B μ ≤ ∑ y, row μ x.val y * (if x ∈ images S B y then 1 else 0) := by
    rw [row_expectation μ x.val (fun y => if x ∈ images S B y then 1 else 0)]
    refine sum_le_sum (fun g _ => ?_)
    by_cases hg : g ∈ B
    · have hx : x ∈ images S B (g • x.val) :=
        mem_filter.mpr ⟨mem_univ _, g⁻¹, hsym g hg, inv_smul_smul g x.val⟩
      simp [hg,hx]
    · rw [ite_eq_right hg]
      exact mul_nonneg (hμ.1 g) (by split <;> norm_num)
  calc
    _ = ∑ _ : S, (Fintype.card S : ℝ)⁻¹ * retained B μ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    _ ≤ ∑ x : S, (Fintype.card S : ℝ)⁻¹ *
        ∑ y, row μ x.val y * (if x ∈ images S B y then 1 else 0) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp x) (by positivity)
    _ = _ := by simp only [success, joint, Finset.mul_sum, mul_ite, mul_one, mul_zero]

/-- Markov's inequality at the twenty radii in the entropy proof. -/
theorem success_of_cost (S : Finset X) [Nonempty S] {B : Finset G}
    (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ)
    {d : G → ℝ} {r a : ℝ} (hr : 0 < r) (hball : ∀ g, d g ≤ r → g ∈ B)
    (hc : ∑ g, μ g * d g ^ 2 ≤ a * r ^ 2) :
    1 - a ≤ success (joint S μ) (images S B) := by
  refine le_trans ?_ (success_lower S hsym hμ)
  apply sub_le_comm.mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  exact (retained_bound hμ d r hr.le hball).trans hc

/-- A large list of translates exists in every finite action with the
collision trace and second-moment bounds in lines 1805 and 1825. The
inequality uses D as any common upper bound on log list sizes. -/
theorem orbit_list (S : Finset X) [Nonempty S] {B : Finset G}
    (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ)
    (htrace : fixedTrace X (gram μ) ≤ 3/2)
    {d : G → ℝ} {r : ℝ} (hr : 0 < r) (hball : ∀ g, d g ≤ r → g ∈ B)
    (hc : ∀ m : ℕ, m < 20 →
      ∑ g, power μ (m+1) g * d g ^ 2 ≤ ((m:ℝ)+1)/20 * r ^ 2)
    {A D : ℝ} (ha : log (Fintype.card X) ≤ A)
    (hb : 4999/10000 * A ≤ log (S.card : ℝ)) (hl : 20 * log 3 ≤ 1/1000 * A)
    (hD : ∀ y, ((images S B y).card : ℝ) ≤ exp D) : 0.447 * A ≤ D := by
  let : Nonempty X := Nonempty.map (fun x : S => x.val) inferInstance
  rw [trace_gram] at htrace
  have hin (m : ℕ) (x : S) (y : X) : 0 ≤ joint S (power μ m) x y :=
    mul_nonneg (by positivity) ((row_law (power_law hμ m) x.val).1 y)
  apply list_bound (fun m => joint S (power μ m)) hin
    (fun m => joint_row S (power_law hμ m)) (joint_start (G := G) S).ge
    (fun m => joint_step S μ (power μ m))
    (fun x => (row_law hμ x).1) (fun x => (row_law hμ x).2) htrace hD _ ha _ hl
  · exact fun m hm => success_of_cost S hsym (power_law hμ (m+1)) hr hball (hc m hm)
  · simpa using hb

/-- The injective tuples whose entries belong to the peak class. -/
def starts {n : ℕ} (F : Finset (Fin n)) (t : ℕ) : Finset (Fin t ↪ Fin n) :=
  univ.filter fun w => ∀ i, w i ∈ F


/-- The entropy list bound (1817) at level t, with an explicit large-n
threshold. The action may in particular be the diagonal permutation action. -/
theorem tuple_list {n t : ℕ} [MulAction G (Fin t ↪ Fin n)] {F : Finset (Fin n)}
    (hL : 22000 ≤ log (n : ℝ)) (ht : 1 ≤ t)
    (htn : (t : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F.card : ℝ))
    {B : Finset G} (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ)
    (htrace : fixedTrace (Fin t ↪ Fin n) (gram μ) ≤ 3/2)
    {d : G → ℝ} {r : ℝ} (hr : 0 < r) (hball : ∀ g, d g ≤ r → g ∈ B)
    (hc : ∀ m : ℕ, m < 20 →
      ∑ g, power μ (m+1) g * d g ^ 2 ≤ ((m:ℝ)+1)/20 * r ^ 2)
    {D : ℝ} (hD : ∀ y, ((images (starts F t) B y).card : ℝ) ≤ exp D) :
    0.447 * (t * log (n:ℝ)) ≤ D := by
  have htf := WalkCard.two_mul_le_of_level hL htn hF
  have hfn : F.card ≤ n := by simpa using card_le_univ F
  obtain ⟨ha,hb,hl⟩ := WalkCard.card_bounds hL ht htf hfn hF
  have hs : (starts F t).card = F.card.descFactorial t := WalkCard.card_tuples_in F t
  have : Nonempty (starts F t) := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_coe, hs]
    exact Nat.descFactorial_pos.mpr (by omega)
  refine orbit_list (starts F t) hsym hμ htrace hr hball hc ?_ ?_ hl hD
  · simpa only [Fintype.card_embedding_eq, Fintype.card_fin] using ha
  · rwa [hs]

end Six.WalkOrbit
