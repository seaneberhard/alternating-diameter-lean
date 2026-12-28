import Six.PromoInsert

/-!
Backwards exposure on uniform training lists, paper.tex 1995–2005 and 3056.
Swapping the last position with each occurrence of that prefix realises the
conditional average, including repeated letters.
-/
noncomputable section

namespace Six.PromoExposure
open Finset Real PromoInsert

variable {n : ℕ} {Ω X : Type*}

/-- The finite second-moment inequality used for both exposure orders. -/
theorem count_deviations [Fintype Ω] (R : Finset (Fin n)) (D : Fin n → Ω → ℝ)
    {M ε : ℝ} (hM : ∀ i ∈ R, ∀ x, (D i x)^2 ≤ M^2)
    (orth : ∀ i ∈ R, ∀ j ∈ R, i < j → ∑ x, D i x * D j x = 0)
    (hε : 0 ≤ ε) (S : Finset Ω) (hS : ∀ x ∈ S, ε ≤ ∑ i ∈ R, D i x) :
    (S.card : ℝ) * ε^2 ≤ Fintype.card Ω * (R.card * M^2) := by
  have diag (i) (hi : i ∈ R) :
      (∑ x, D i x * ∑ j ∈ R, D j x) = ∑ x, (D i x)^2 := by
    simp_rw [mul_sum]
    rw [sum_comm, sum_eq_single_of_mem i hi]
    · simp only [sq]
    · intro j hj hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · simpa only [mul_comm] using orth j hj i hi hlt
      · exact orth i hi j hj hgt
  calc
    _ = ∑ _x ∈ S, ε^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, (∑ i ∈ R, D i x)^2 :=
      sum_le_sum fun x hx => pow_le_pow_left₀ hε (hS x hx) _
    _ ≤ ∑ x, (∑ i ∈ R, D i x)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = ∑ i ∈ R, ∑ x, (D i x)^2 := by
      simp only [sq, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i hi => by simpa only [sq] using diag i hi
    _ ≤ ∑ _i ∈ R, ∑ _x : Ω, M^2 := by
      exact sum_le_sum fun i hi => sum_le_sum fun x _ => hM i hi x
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

abbrev Loss (X : Type*) := ∀ {k : ℕ}, (Fin k → X) → Fin k → ℝ

/-- Relabelling occurrences cannot change their loss. -/
def Symmetric (z : Loss X) : Prop :=
  ∀ {k : ℕ} (τ : Equiv.Perm (Fin k)) (x : Fin k → X) j, z (reorder τ x) j = z x (τ j)

def incl (i : Fin n) (j : Fin (i.val+1)) : Fin n :=
  ⟨j.val, lt_of_lt_of_le j.isLt i.isLt⟩

def lastLoss (z : Loss X) (i : Fin n) (x : Fin n → X) : ℝ :=
  z (x ∘ incl i) (Fin.last i.val)

def meanLoss (z : Loss X) (i : Fin n) (x : Fin n → X) : ℝ :=
  (∑ j, z (x ∘ incl i) j) / (i.val + 1 : ℕ)

def diff (z : Loss X) (i : Fin n) (x : Fin n → X) := lastLoss z i x - meanLoss z i x

lemma swap_restrict (i : Fin n) (u v : Fin (i.val+1)) (x : Fin n → X) :
    reorder (Equiv.swap (incl i u) (incl i v)) x ∘ incl i =
    reorder (Equiv.swap u v) (x ∘ incl i) := by
  have hinj : Function.Injective (incl i) := fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)
  funext j
  exact congrArg x (hinj.swap_apply u v j)

variable {z : Loss X}

lemma diff_swap (hz : Symmetric z) (i : Fin n) (u v : Fin (i.val+1)) (x : Fin n → X) :
    diff z i (reorder (Equiv.swap (incl i u) (incl i v)) x) =
      z (x ∘ incl i) (Equiv.swap u v (Fin.last i.val)) - meanLoss z i x := by
  unfold diff lastLoss meanLoss
  rw [swap_restrict]
  simp only [hz _ _ _]
  rw [Equiv.sum_comp (Equiv.swap u v) (z (x ∘ incl i))]

lemma diff_later (hz : Symmetric z) {i j : Fin n} (hij : i < j)
    (k : Fin (i.val+1)) (x : Fin n → X) :
    diff z j (reorder (Equiv.swap i (incl i k)) x) = diff z j x := by
  let u : Fin (j.val+1) := ⟨i.val, by omega⟩
  let v : Fin (j.val+1) := ⟨k.val, by omega⟩
  have hu : Fin.last j.val ≠ u := by
    intro h; have he : j.val = i.val := congrArg (@Fin.val (j.val+1)) h; omega
  have hv : Fin.last j.val ≠ v := by
    intro h; have he : j.val = k.val := congrArg (@Fin.val (j.val+1)) h; omega
  change diff z j (reorder (Equiv.swap (incl j u) (incl j v)) x) = _
  rw [diff_swap hz, Equiv.swap_apply_of_ne_of_ne hu hv]
  rfl

lemma sum_diff_swaps (hz : Symmetric z) (i : Fin n) (x : Fin n → X) :
    ∑ k, diff z i (reorder (Equiv.swap i (incl i k)) x) = 0 := by
  have each (k : Fin (i.val+1)) : diff z i (reorder (Equiv.swap i (incl i k)) x) =
      z (x ∘ incl i) k - meanLoss z i x := by
    change diff z i (reorder (Equiv.swap (incl i (Fin.last i.val)) (incl i k)) x) = _
    rw [diff_swap hz, Equiv.swap_apply_left]
  have hp : (0 : ℝ) < ((i.val+1 : ℕ) : ℝ) := by positivity
  simp only [each, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    meanLoss, mul_div_cancel₀ _ hp.ne', sub_self]

/-- The loss of a later distinguished occurrence is unchanged under any
swap in a strictly earlier prefix. The earlier centred loss averages to zero. -/
theorem orthogonal [Fintype X] (hz : Symmetric z) {i j : Fin n} (hij : i < j) :
    ∑ x : Fin n → X, diff z i x * diff z j x = 0 := by
  let f (x : Fin n → X) := diff z i x * diff z j x
  have hzero : ∑ k, ∑ x : Fin n → X, f (reorder (Equiv.swap i (incl i k)) x) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    simp only [f, diff_later hz hij, ← sum_mul, sum_diff_swaps hz, zero_mul]
  simp only [Equiv.sum_comp _ f, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hzero
  have hp : (0 : ℝ) < ((i.val+1 : ℕ) : ℝ) := by positivity
  exact (mul_eq_zero.mp hzero).resolve_left hp.ne'

/-- The general backwards-exposure bound. R selects just the rounds after
the prescribed beginning. -/
theorem reverse_tail [Fintype X] (R : Finset (Fin n)) (hz : Symmetric z)
    {M ε : ℝ} (hM : ∀ {k} (x : Fin k → X) j, 0 ≤ z x j ∧ z x j ≤ M)
    (b : Fin n → ℝ) (hb : ∀ i ∈ R, ∀ x, meanLoss z i x ≤ b i) (hε : 0 ≤ ε) :
    (((univ : Finset (Fin n → X)).filter fun x =>
       (∑ i ∈ R, b i) + ε ≤ ∑ i ∈ R, lastLoss z i x).card : ℝ) * ε^2 ≤
      Fintype.card (Fin n → X) * (R.card * M^2) := by
  apply count_deviations R (diff z) _ (fun _ _ _ _ hij => orthogonal hz hij) hε
  · intro x hx
    have hl := (mem_filter.mp hx).2
    unfold diff
    rw [sum_sub_distrib]
    linarith only [hl, sum_le_sum (s := R) (fun i hi => hb i hi x)]
  · intro i _ x
    have hp : (0 : ℝ) < ((i.val+1 : ℕ) : ℝ) := by positivity
    have ha : 0 ≤ meanLoss z i x :=
      div_nonneg (sum_nonneg fun j _ => (hM _ j).1) hp.le
    have hc : meanLoss z i x ≤ M := by
      unfold meanLoss
      rw [div_le_iff₀ hp, mul_comm]
      calc
        _ ≤ ∑ _j : Fin (i.val+1), M := sum_le_sum fun j _ => (hM _ j).2
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL : 0 ≤ lastLoss z i x ∧ lastLoss z i x ≤ M := hM _ _
    unfold diff
    exact sq_le_sq' (by linarith) (by linarith)

end Six.PromoExposure
