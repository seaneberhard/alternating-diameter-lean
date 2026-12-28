import Six.NestLoss

/-! Simultaneous choice of the two conjugators from finite moment bounds,
paper.tex lines 939–949, 951–977 and 981. The index i may encode both
conjugators. All levels use the same draw. -/

noncomputable section
open Finset Six.NestLoss
namespace Six.NestSelection

variable {X I : Type*} [Fintype X] [DecidableEq X]

/-- Discarded mass plus the scaled squared deviation. -/
def singleError (n : ℝ) (K : X → X → ℝ) : ℝ :=
  (∑ x, (1 - ∑ z, K x z)) + n * (∑ x, ∑ z, (K x z - 1 / n) ^ 2)

def pairError (n : ℝ) (P : Pair X → Pair X → ℝ) : ℝ :=
  ∑ s, ∑ t, (P s t - 1 / (n * (n - 1))) ^ 2

def candidateError (n : ℝ) (K : X → X → ℝ) (C : Finset X) : ℝ :=
  ∑ x ∈ C, loss n (K x)

/-- The deterministic centre m is f²/n. The last stage does not need a
set of fresh letters, so the second sum stops one stage earlier. -/
def score (n ε η m : ℝ) (e : ℕ)
    (K : ℕ → X → X → ℝ) (P : ℕ → Pair X → Pair X → ℝ) (C : ℕ → Finset X) : ℝ :=
  (∑ j ∈ range (e+1), (singleError n (K j) / (η^2 * n) + pairError n (P j) / ε^2)) +
  (∑ j ∈ range e, ((((C j).card:ℝ) - m)^2 / (m / 3)^2 +
    candidateError n (K j) (C j) / ((m / 3) * η)))

variable {n ε η m : ℝ} {e k : ℕ}

lemma candidate_count (hη : 0 < η) (hk : (k:ℝ) ≤ m / 3)
    (K : X → X → ℝ) (C : Finset X) (hrow : ∀ x, ∑ z, K x z ≤ 1)
    (hdev : ((C.card:ℝ) - m)^2 ≤ (m / 3)^2)
    (hloss : candidateError n K C ≤ (m / 3) * η) :
    k ≤ (C ∩ goodLetters n η K).card := by
  let G := goodLetters n η K
  have bad : ((C \ G).card:ℝ) ≤ m / 3 := by
    apply le_of_mul_le_mul_right _ hη
    refine le_trans ?_ hloss
    calc
      _ = ∑ _x ∈ C \ G, η := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ C \ G, loss n (K x) := by
        refine sum_le_sum fun x hx => (lt_of_not_ge ?_).le
        exact fun he => (mem_sdiff.mp hx).2 (mem_goodLetters.mpr he)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset fun x _ _ => loss_nonneg (hrow x)
  have count : ((C \ G).card:ℝ) + ((C ∩ G).card:ℝ) = (C.card:ℝ) := by
    exact_mod_cast card_sdiff_add_card_inter C G
  have enough : 2 * m / 3 ≤ (C.card:ℝ) := by nlinarith only [hdev, hk, Nat.cast_nonneg (α := ℝ) k]
  change k ≤ (C ∩ G).card
  exact Nat.cast_le (α := ℝ) |>.mp (by linarith only [bad, count, enough, hk])

variable [Fintype I] {q : I → ℝ} {K : I → ℕ → X → X → ℝ}
  {P : I → ℕ → Pair X → Pair X → ℝ} {C : I → ℕ → Finset X}

private lemma draw (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1)
    {f : I → ℝ} (h : ∑ i, q i * f i < 1) : ∃ i, 0 < q i ∧ f i < 1 := by
  by_contra! he
  have bad : ∑ i, q i ≤ ∑ i, q i * f i := by
    refine sum_le_sum fun i _ => ?_
    rcases (hq i).eq_or_lt with hi | hi
    · simp [← hi]
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (he i hi) hi.le
  exact (not_lt.mpr (h1 ▸ bad)) h

/-- Select the same pair of conjugators for all sizes and all fresh sets. -/
theorem select (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1)
    (hn : 0 < n) (hε : 0 < ε) (hη : 0 < η) (hm : 0 < m) (hk : (k:ℝ) ≤ m / 3)
    (hrow : ∀ i j, j ≤ e → ∀ x, ∑ z, K i j x z ≤ 1)
    (hscore : (∑ i, q i * score n ε η m e (K i) (P i) (C i)) < 1) :
    ∃ i, 0 < q i ∧
      (∀ j ≤ e, ((goodLetters n η (K i j))ᶜ.card:ℝ) ≤ η * n) ∧
      (∀ j ≤ e, pairError n (P i j) ≤ ε^2) ∧
      (∀ j < e, k ≤ ((C i j) ∩ goodLetters n η (K i j)).card) := by
  obtain ⟨i, hi, h⟩ := draw hq h1 hscore
  let A (j : ℕ) := singleError n (K i j) / (η^2 * n)
  let B (j : ℕ) := pairError n (P i j) / ε^2
  let D (j : ℕ) := (((C i j).card:ℝ) - m)^2 / (m / 3)^2
  let E (j : ℕ) := candidateError n (K i j) (C i j) / ((m / 3) * η)
  change (∑ j ∈ range (e+1), (A j + B j)) + (∑ j ∈ range e, (D j + E j)) < 1 at h
  have ha (j : ℕ) (hj : j ≤ e) : 0 ≤ A j := by
    have hmass := sum_nonneg (s := univ) fun x _ => sub_nonneg.mpr (hrow i j hj x)
    unfold A singleError
    exact div_nonneg (add_nonneg hmass (mul_nonneg hn.le
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))) (by positivity)
  have hb (j : ℕ) : 0 ≤ B j := by
    unfold B pairError
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hd (j : ℕ) : 0 ≤ D j := by unfold D; positivity
  have he (j : ℕ) (hj : j < e) : 0 ≤ E j :=
    div_nonneg (sum_nonneg fun x _ => loss_nonneg (hrow i j hj.le x)) (by positivity)
  have hab (j : ℕ) (hj : j ∈ range (e+1)) : 0 ≤ A j + B j :=
    add_nonneg (ha j (Nat.lt_succ_iff.mp (mem_range.mp hj))) (hb j)
  have hde (j : ℕ) (hj : j ∈ range e) : 0 ≤ D j + E j :=
    add_nonneg (hd j) (he j (mem_range.mp hj))
  have bound (j : ℕ) (hj : j ≤ e) : A j + B j ≤ 1 := by
    refine (single_le_sum hab (mem_range.mpr (Nat.lt_succ_of_le hj))).trans ?_
    linarith only [h, sum_nonneg hde]
  refine ⟨i, hi, ?_, ?_, ?_⟩
  · intro j hj
    apply good_size hn hη _ (hrow i j hj)
    exact (div_le_one (by positivity : 0 < η ^ 2 * n)).mp
      (show A j ≤ 1 by linarith only [bound j hj, hb j])
  · intro j hj
    exact (div_le_one (by positivity : 0 < ε ^ 2)).mp
      (show B j ≤ 1 by linarith only [bound j hj, ha j hj])
  · intro j hj
    have hj' : D j + E j ≤ 1 := by
      refine (single_le_sum hde (mem_range.mpr hj)).trans ?_
      linarith only [h, sum_nonneg hab]
    apply candidate_count hη hk _ _ (hrow i j hj.le)
    · exact (div_le_one (by positivity : 0 < (m / 3)^2)).mp
        (show D j ≤ 1 by linarith only [hj', he j hj])
    · exact (div_le_one (by positivity : 0 < (m / 3) * η)).mp
        (show E j ≤ 1 by linarith only [hj', hd j])

end Six.NestSelection


namespace Six.NestSelection

open Finset Six.NestLoss
variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
variable {n ε η m : ℝ} {e : ℕ} {q : I → ℝ} {K : I → ℕ → X → X → ℝ}
  {P : I → ℕ → Pair X → Pair X → ℝ} {C : I → ℕ → Finset X}

private lemma mean_two {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f g : I → ℕ → ℝ}
    (hf : ∀ j < e, ∑ i, q i * f i j ≤ A) (hg : ∀ j < e, ∑ i, q i * g i j ≤ B) :
    (∑ i, q i * ∑ j ∈ range e, (f i j / a + g i j / b)) ≤ (e:ℝ) * (A / a + B / b) := by
  simp only [mul_sum, mul_add, ← mul_div_assoc]
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range e, (A / a + B / b) := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_add_distrib, ← sum_div, ← sum_div]
      exact add_le_add (div_le_div_of_nonneg_right (hf j (mem_range.mp hj)) ha.le)
        (div_le_div_of_nonneg_right (hg j (mem_range.mp hj)) hb.le)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_add, ← mul_div_assoc, ← mul_div_assoc]

/-- Combine the estimates before making a draw. The moments for the fresh
set are only required for j < e, those for the kernels also for j = e. -/
theorem mean_score {A B D E : ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hη : 0 < η) (hm : 0 < m)
    (hA : ∀ j ≤ e, (∑ i, q i * singleError n (K i j)) ≤ A)
    (hB : ∀ j ≤ e, (∑ i, q i * pairError n (P i j)) ≤ B)
    (hD : ∀ j < e, (∑ i, q i * (((C i j).card:ℝ) - m)^2) ≤ D)
    (hE : ∀ j < e, (∑ i, q i * candidateError n (K i j) (C i j)) ≤ E) :
    (∑ i, q i * score n ε η m e (K i) (P i) (C i)) ≤
      ((e:ℝ) + 1) * (A / (η^2 * n) + B / ε^2) +
      (e:ℝ) * (D / (m / 3)^2 + E / ((m / 3) * η)) := by
  unfold score
  simp_rw [mul_add (q _) (∑ _j ∈ range (e+1), _) (∑ _j ∈ range e, _)]
  rw [sum_add_distrib, ← Nat.cast_succ]
  apply add_le_add
  · apply mean_two (by positivity) (by positivity)
    · exact fun j hj => hA j (Nat.lt_succ_iff.mp hj)
    · exact fun j hj => hB j (Nat.lt_succ_iff.mp hj)
  · exact mean_two (by positivity) (by positivity) hD hE

omit [DecidableEq X] in
/-- The single-letter input is the sum of the discarded mass estimate
and n times the estimate on the squared deviation. -/
theorem mean_singleError {A B : ℝ} (hn : 0 < n) (L : I → X → X → ℝ)
    (hd : (∑ i, q i * ∑ x, (1 - ∑ z, L i x z)) ≤ A)
    (hs : (∑ i, q i * ∑ x, ∑ z, (L i x z - 1 / n) ^ 2) ≤ B) :
    (∑ i, q i * singleError n (L i)) ≤ A + n * B := by
  simp only [singleError, mul_add, sum_add_distrib]
  apply add_le_add hd
  simp_rw [mul_left_comm (q _) n _, ← mul_sum]
  exact mul_le_mul_of_nonneg_left hs hn.le

/-- Error about m = f²/n, from the lower first moment and upper second
moment. The first moment need only be accurate up to d. -/
theorem count_error {b d : ℝ} (hm : 0 < m) (h1 : ∑ i, q i = 1) (Z : I → ℝ)
    (hfirst : m - d ≤ ∑ i, q i * Z i) (hsecond : ∑ i, q i * Z i^2 ≤ m^2 + b) :
    (∑ i, q i * (Z i - m)^2) ≤ b + 2 * m * d := by
  have he (i : I) : q i * (Z i - m)^2 =
      q i * Z i^2 - 2*m * (q i * Z i) + q i * m^2 := by ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h1]
  linarith only [hsecond, mul_le_mul_of_nonneg_left hfirst hm.le]

/-- Sum the per-letter conditional loss estimates over all candidates.
The conditional bound is given after multiplication by the event mass,
so it also covers letters having zero chance to qualify. -/
theorem mean_candidateError {δ : ℝ} (L : I → X → X → ℝ) (V : I → Finset X)
    (h : ∀ x, (∑ i, if x ∈ V i then q i * loss n (L i x) else 0) ≤
      δ * (∑ i, if x ∈ V i then q i else 0)) :
    (∑ i, q i * candidateError n (L i) (V i)) ≤ δ * (∑ i, q i * ((V i).card:ℝ)) := by
  have he := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_comm, ← mul_sum, sum_comm (s := univ) (t := univ)
    (f := fun x i => if x ∈ V i then q i else 0)] at he
  simp only [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum, sum_const,
    nsmul_eq_mul] at he
  simpa only [candidateError, mul_comm] using he

end Six.NestSelection
