import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp

/-!
# Averaging the wide predictors

The extra factor in the tail of a narrow training record, paper.tex lines
3044–3056. Uniform averaging over subsets keeps the loss on a true training
pair at most the selected fraction of the full wide loss.
-/

namespace Six.PromoMeans

noncomputable section

open Finset

variable {t a : ℕ}

/-- The family of all choices of exactly `a` of the `t` wide tests. -/
def choices (t a : ℕ) := (univ : Finset (Fin t)).powersetCard a

theorem card_choices (t a : ℕ) : (choices t a).card = t.choose a := by
  rw [choices, card_powersetCard, card_univ, Fintype.card_fin]

/-- The extra factor of the decoder weight in lines 3044–3048. -/
def factor (a : ℕ) (p : Fin t → ℝ) : ℝ :=
  (t.choose a : ℝ)⁻¹ * ∑ I ∈ choices t a, ∏ i ∈ I, p i

@[simp] theorem factor_zero (p : Fin t → ℝ) : factor 0 p = 1 := by
  simp [factor, choices]

theorem factor_pos (ha : a ≤ t) (p : Fin t → ℝ) (hp : ∀ i, 0 < p i) :
    0 < factor a p := by
  have hc : 0 < (t.choose a : ℝ) := by exact_mod_cast Nat.choose_pos ha
  apply mul_pos (inv_pos.mpr hc)
  apply sum_pos (fun I _ => prod_pos fun i _ => hp i)
  exact card_pos.mp ((card_choices t a).symm ▸ Nat.choose_pos ha)

theorem factor_le_one (ha : a ≤ t) (p : Fin t → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 1) : factor a p ≤ 1 := by
  have hc : 0 < (t.choose a : ℝ) := by exact_mod_cast Nat.choose_pos ha
  calc
    factor a p ≤ (t.choose a : ℝ)⁻¹ * ∑ _I ∈ choices t a, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      exact sum_le_sum fun I _ => prod_le_one₀ (fun i _ => hp i) (fun i _ => hp' i)
    _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one, card_choices, inv_mul_cancel₀ hc.ne']

/-- Fixing a test and removing it leaves an arbitrary subset of one smaller size. -/
theorem card_containing (i : Fin (t + 1)) :
    ((choices (t + 1) (a + 1)).filter fun I => i ∈ I).card = t.choose a := by
  simpa [choices, singleton_subset_iff] using
    card_filter_powersetCard_subset ({i} : Finset (Fin (t + 1))) univ (a + 1)
      (subset_univ _) (by simp)

/-- Exact double count, including the case of no tests. -/
theorem average_subset_sum (ha : a ≤ t) (v : Fin t → ℝ) :
    (t.choose a : ℝ)⁻¹ * (∑ I ∈ choices t a, ∑ i ∈ I, v i) =
      (a : ℝ) / t * ∑ i, v i := by
  cases a with
  | zero => simp [choices]
  | succ a =>
    cases t with
    | zero => omega
    | succ t =>
      have hsub (I : Finset (Fin (t + 1))) :
          (∑ i ∈ I, v i) = ∑ i, if i ∈ I then v i else 0 := by
        rw [← sum_filter]
        simp
      have hsum : (∑ I ∈ choices (t + 1) (a + 1), ∑ i ∈ I, v i) =
          (t.choose a : ℝ) * ∑ i, v i := by
        rw [sum_congr rfl (fun I _ => hsub I)]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, card_containing]
      have hc : 0 < ((t + 1).choose (a + 1) : ℝ) := by exact_mod_cast Nat.choose_pos ha
      have ht : 0 < ((t + 1 : ℕ) : ℝ) := by positivity
      have hmul : ((t + 1 : ℕ) : ℝ) * (t.choose a : ℝ) =
          ((t + 1).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq t a
      rw [hsum, ← mul_assoc]
      congr 1
      field_simp
      rw [mul_comm, hmul]

/-- Jensen's inequality for the log, followed by the exact incidence count.
No restriction on `p i` beyond positivity is needed. -/
theorem neg_log_factor_le (ha : a ≤ t) (p : Fin t → ℝ) (hp : ∀ i, 0 < p i) :
    -Real.log (factor a p) ≤ (a : ℝ) / t * (-Real.log (∏ i, p i)) := by
  have hc : 0 < (t.choose a : ℝ) := by exact_mod_cast Nat.choose_pos ha
  have hw : (∑ _I ∈ choices t a, (t.choose a : ℝ)⁻¹) = 1 := by
    rw [sum_const, nsmul_eq_mul, card_choices, mul_inv_cancel₀ hc.ne']
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := choices t a) (w := fun _ => (t.choose a : ℝ)⁻¹)
    (p := fun I => ∏ i ∈ I, p i) (fun _ _ => (inv_pos.mpr hc).le) hw
    (fun _ _ => prod_pos fun i _ => hp i)
  have hlog (I : Finset (Fin t)) :
      Real.log (∏ i ∈ I, p i) = ∑ i ∈ I, Real.log (p i) :=
    Real.log_prod fun i _ => (hp i).ne'
  rw [mul_neg, neg_le_neg_iff, hlog univ, ← average_subset_sum ha (fun i => Real.log (p i))]
  simpa only [smul_eq_mul, ← mul_sum, hlog, factor] using hj

/-- On the selected letters the mean extra cost is at most `a * b`, with
`b = β L`. The sum form also applies to an empty set. -/
theorem sum_neg_log_factor_le {X : Type*} (H : Finset X) (ha : a ≤ t)
    (p : X → Fin t → ℝ) (hp : ∀ x ∈ H, ∀ i, 0 < p x i) (b : ℝ)
    (hH : (∑ x ∈ H, -Real.log (∏ i, p x i)) ≤ H.card * ((t : ℝ) * b)) :
    (∑ x ∈ H, -Real.log (factor a (p x))) ≤ H.card * ((a : ℝ) * b) := by
  by_cases ht : t = 0
  · have ha0 : a = 0 := Nat.eq_zero_of_le_zero (ht ▸ ha)
    simp [ha0]
  calc
    _ ≤ ∑ x ∈ H, ((a : ℝ) / t * (-Real.log (∏ i, p x i))) :=
      sum_le_sum fun x hx => neg_log_factor_le ha (p x) (hp x hx)
    _ ≤ (a : ℝ) / t * (H.card * ((t : ℝ) * b)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by
      have hne : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      field_simp

/-- Smoothing bounds each individual log loss by `B = 2 L`. Only the
`a` tests in a subset have to be charged. -/
theorem neg_log_factor_bounds (ha : a ≤ t) (p : Fin t → ℝ) (hp : ∀ i, 0 < p i)
    (hp' : ∀ i, p i ≤ 1) (B : ℝ) (hB : ∀ i, -Real.log (p i) ≤ B) :
    0 ≤ -Real.log (factor a p) ∧ -Real.log (factor a p) ≤ a * B := by
  refine ⟨neg_nonneg.mpr <| Real.log_nonpos (factor_pos ha p hp).le
    (factor_le_one ha p (fun i => (hp i).le) hp'), ?_⟩
  have htot : -Real.log (∏ i, p i) ≤ t * B := by
    rw [Real.log_prod (fun i _ => (hp i).ne'), ← sum_neg_distrib]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => hB i)
  by_cases ht : t = 0
  · have ha0 : a = 0 := Nat.eq_zero_of_le_zero (ht ▸ ha)
    simp [ha0]
  refine (neg_log_factor_le ha p hp).trans ?_
  refine (mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ (a : ℝ) / t)).trans_eq ?_
  have hne : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  field_simp

/-! ### Uniform samples from H (paper.tex line 3056) -/

variable {X J : Type*} [Fintype J] [DecidableEq J]

/-- All independent training lists with entries in the selected set. For the
two narrow tests we may take `J = Fin 2 × Fin (ℓ - h₀)`. -/
def samples (H : Finset X) (J : Type*) [Fintype J] [DecidableEq J] : Finset (J → X) :=
  Fintype.piFinset fun _ : J => H

theorem sum_cross_zero (H : Finset X) (v : X → ℝ) (hv : ∑ x ∈ H, v x = 0)
    (i j : J) (hij : i ≠ j) :
    ∑ r ∈ samples H J, v (r i) * v (r j) = 0 := by
  let w (k : J) (x : X) := (if k = i then v x else 1) * (if k = j then v x else 1)
  have hw (r : J → X) : v (r i) * v (r j) = ∏ k, w k (r k) := by
    simp only [w, prod_mul_distrib]
    rw [Fintype.prod_ite_eq' i (fun k => v (r k)), Fintype.prod_ite_eq' j (fun k => v (r k))]
  rw [sum_congr rfl (fun r _ => hw r), samples, sum_prod_piFinset H w]
  exact prod_eq_zero (mem_univ i) (by simp [w, hij, hv])

/-- A direct finite second moment estimate. The off-diagonal terms cancel
by summing one of the two independent coordinates. -/
theorem sum_sq_le (H : Finset X) (J : Type*) [Fintype J] [DecidableEq J]
    (v : X → ℝ) (hv : ∑ x ∈ H, v x = 0) (M : ℝ) (hM : ∀ x ∈ H, v x ^ 2 ≤ M ^ 2) :
    (∑ r ∈ samples H J, (∑ i, v (r i)) ^ 2) ≤
      (samples H J).card * ((Fintype.card J : ℝ) * M ^ 2) := by
  let S := samples H J
  have hdiag (i : J) :
      (∑ r ∈ S, v (r i) * ∑ j, v (r j)) = ∑ r ∈ S, v (r i) ^ 2 := by
    simp_rw [mul_sum]
    rw [sum_comm, sum_eq_single i]
    · simp only [sq]
    · exact fun j _ hji => sum_cross_zero H v hv i j (Ne.symm hji)
    · simp
  calc
    _ = ∑ i : J, ∑ r ∈ S, v (r i) ^ 2 := by
      simp only [sq, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by simpa only [sq] using hdiag i
    _ ≤ ∑ _i : J, ∑ _r ∈ S, M ^ 2 := by
      exact sum_le_sum fun i _ => sum_le_sum fun r hr => hM _ (Fintype.mem_piFinset.mp hr i)
    _ = _ := by
      simp only [S, sum_const, card_univ, nsmul_eq_mul]
      ring

/-- Chebyshev's bound for a sum of independent uniformly sampled charges.
The event count is left unnormalised to make all cardinalities explicit. -/
theorem count_upper_tail (H : Finset X) (hH : H.Nonempty)
    (J : Type*) [Fintype J] [DecidableEq J] (f : X → ℝ) (M b ε : ℝ)
    (hf : ∀ x ∈ H, 0 ≤ f x ∧ f x ≤ M)
    (hb : (∑ x ∈ H, f x) ≤ H.card * b) (hε : 0 ≤ ε) :
    (((samples H J).filter fun r => Fintype.card J * b + ε ≤ ∑ i, f (r i)).card : ℝ) * ε ^ 2 ≤
      (samples H J).card * ((Fintype.card J : ℝ) * M ^ 2) := by
  let μ := (∑ x ∈ H, f x) / H.card
  have hcard : (0 : ℝ) < H.card := by exact_mod_cast card_pos.mpr hH
  have hμ : 0 ≤ μ := div_nonneg (sum_nonneg fun x hx => (hf x hx).1) hcard.le
  have hμb : μ ≤ b := (div_le_iff₀ hcard).mpr (by rw [mul_comm]; exact hb)
  have hμM : μ ≤ M := by
    apply (div_le_iff₀ hcard).mpr
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => (hf x hx).2
  let v (x : X) := f x - μ
  have hv : ∑ x ∈ H, v x = 0 := by
    simp only [v, sum_sub_distrib, sum_const, nsmul_eq_mul, μ]
    rw [mul_div_cancel₀ _ hcard.ne', sub_self]
  have hM (x : X) (hx : x ∈ H) : v x ^ 2 ≤ M ^ 2 := by
    obtain ⟨h₁,h₂⟩ := hf x hx
    apply sq_le_sq' <;> dsimp [v] <;> linarith
  let bad := (samples H J).filter fun r => Fintype.card J * b + ε ≤ ∑ i, f (r i)
  calc
    _ = ∑ _r ∈ bad, ε ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ bad, (∑ i, v (r i)) ^ 2 := by
      apply sum_le_sum
      intro r hr
      have hr' := (mem_filter.mp hr).2
      have hlow : ε ≤ ∑ i, v (r i) := by
        simp only [v, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        have he := mul_le_mul_of_nonneg_left hμb (Nat.cast_nonneg (Fintype.card J))
        linarith
      exact pow_le_pow_left₀ hε hlow _
    _ ≤ ∑ r ∈ samples H J, (∑ i, v (r i)) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := sum_sq_le H J v hv M hM

/-- Explicit exceptional count for the extra wide charges on all narrow
training letters. This is the variance step in line 3056 with `B = 2 L` and
`b = β L`, conditional on the selected set and the shifts. -/
theorem count_factor_tail (H : Finset X) (hH : H.Nonempty)
    (J : Type*) [Fintype J] [DecidableEq J] (ha : a ≤ t)
    (p : X → Fin t → ℝ) (hp : ∀ x ∈ H, ∀ i, 0 < p x i) (hp' : ∀ x ∈ H, ∀ i, p x i ≤ 1)
    (B b ε : ℝ) (hB : ∀ x ∈ H, ∀ i, -Real.log (p x i) ≤ B)
    (hb : (∑ x ∈ H, -Real.log (∏ i, p x i)) ≤ H.card * ((t : ℝ) * b)) (hε : 0 ≤ ε) :
    (((samples H J).filter fun r => Fintype.card J * ((a : ℝ) * b) + ε ≤
      ∑ j, -Real.log (factor a (p (r j)))).card : ℝ) * ε ^ 2 ≤
      (samples H J).card * ((Fintype.card J : ℝ) * ((a : ℝ) * B) ^ 2) :=
  count_upper_tail H hH J (fun x => -Real.log (factor a (p x))) (a * B) (a * b) ε
    (fun x hx => neg_log_factor_bounds ha (p x) (hp x hx) (hp' x hx) B (hB x hx))
    (sum_neg_log_factor_le H ha p hp b hb) hε

/-- The number of labelled draws depends on the selected set only through
its cardinality. This permits the common rank space of line 3076. -/
theorem card_samples (H : Finset X) (J : Type*) [Fintype J] [DecidableEq J] :
    (samples H J).card = H.card ^ Fintype.card J := by
  simp [samples, Fintype.card_piFinset]

/-- Coordinatewise shifts preserving H do not change the number of samples
satisfying any event. Hence the shifted-back lists still have the independent
uniform law, conditional on H and the shifts (line 3056). -/
theorem count_shifted_samples (H : Finset X) (e : J → Equiv.Perm X)
    (he : ∀ j, ∀ x ∈ H, e j x ∈ H) (P : (J → X) → Prop) [DecidablePred P] :
    ((samples H J).filter fun r => P (fun j => e j (r j))).card =
      ((samples H J).filter P).card := by
  classical
  let E (r : J → X) (j : J) := e j (r j)
  have hinj : Function.Injective E := by
    intro r s hrs
    exact funext fun j => (e j).injective (congrFun hrs j)
  have hperm : (samples H J).image E = samples H J := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      exact fun r hr => Fintype.mem_piFinset.mpr fun j => he j _ (Fintype.mem_piFinset.mp hr j)
    · rw [card_image_of_injective _ hinj]
  have h := congrArg Finset.card (filter_image (s := samples H J) (f := E) (p := P))
  rw [hperm, card_image_of_injective _ hinj] at h
  exact h.symm

/-- Exceptional count for the original draws when the charges are measured
after shifting each training letter back. -/
theorem count_shifted_factor_tail (H : Finset X) (hH : H.Nonempty)
    (e : J → Equiv.Perm X) (he : ∀ j, ∀ x ∈ H, e j x ∈ H) (ha : a ≤ t)
    (p : X → Fin t → ℝ) (hp : ∀ x ∈ H, ∀ i, 0 < p x i) (hp' : ∀ x ∈ H, ∀ i, p x i ≤ 1)
    (B b ε : ℝ) (hB : ∀ x ∈ H, ∀ i, -Real.log (p x i) ≤ B)
    (hb : (∑ x ∈ H, -Real.log (∏ i, p x i)) ≤ H.card * ((t : ℝ) * b)) (hε : 0 ≤ ε) :
    (((samples H J).filter fun r => Fintype.card J * ((a : ℝ) * b) + ε ≤
      ∑ j, -Real.log (factor a (p (e j (r j))))).card : ℝ) * ε ^ 2 ≤
      (H.card ^ Fintype.card J : ℕ) * ((Fintype.card J : ℝ) * ((a : ℝ) * B) ^ 2) := by
  rw [count_shifted_samples H e he (fun r => Fintype.card J * ((a : ℝ) * b) + ε ≤
    ∑ j, -Real.log (factor a (p (r j)))), ← card_samples]
  exact count_factor_tail H hH J ha p hp hp' B b ε hB hb hε

end

end Six.PromoMeans
