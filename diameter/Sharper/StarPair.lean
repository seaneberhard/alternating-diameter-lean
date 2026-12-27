import StarBase
import JointWords

/-! Off-diagonal estimate for the common-output product. Only an upper
bound on the image probabilities of ordered distinct pairs is needed. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.StarPair
open Core StarBase

variable {n : ℕ} [NeZero n] {P : Type} [Fintype P]
variable {F : Arr P n}

theorem Q_nonneg (hf : ∀ z a, 0 ≤ F z a) (i j : Fin n) : 0 ≤ Q F i j :=
  Law.ex_nonneg _ _ fun z => mul_nonneg (hf z i) (hf z j)

theorem mixed_nonneg (ν : Law (A n)) (hf : ∀ z a, 0 ≤ F z a) (a b : Fin n) :
    0 ≤ ν.ex (fun v => Q F (v.val a) (v.val b)) :=
  ν.ex_nonneg _ fun _ => Q_nonneg hf _ _

/-- The sum over all ordered pairs is the second moment of the row sum. -/
theorem sum_Q (F : Arr P n) :
    ∑ i, ∑ j, Q F i j = (unif (Input P n)).ex (fun z => (∑ i, F z i) ^ 2) := by
  simp only [Q, ← Law.ex_sum]
  apply Law.ex_congr
  intro z
  rw [pow_two, sum_mul]
  simp only [mul_sum]

omit [NeZero n] in
/-- The diagonal event is impossible. Thus the same upper bound works
when testing against an arbitrary nonnegative function on all pairs. -/
theorem pair_test {ν : Law (A n)} {a b : Fin n} (hab : a ≠ b)
    {p : ℝ} (hp : 0 ≤ p)
    (hmix : ∀ i j, i ≠ j → ν.ex (event₂ a b i j) ≤ p)
    (D : Fin n → Fin n → ℝ) (hD : ∀ i j, 0 ≤ D i j) :
    ν.ex (fun v => D (v.val a) (v.val b)) ≤ (∑ i, ∑ j, D i j) * p := by
  have hall (i j : Fin n) : ν.ex (event₂ a b i j) ≤ p := by
    by_cases hij : i = j
    · subst j
      refine ν.ex_le_const fun v => ?_
      have hx : ¬ (v.val a = i ∧ v.val b = i) :=
        fun h => hab (v.val.injective (h.1.trans h.2.symm))
      simpa only [event₂, ite_eq_right hx] using hp
    · exact hmix i j hij
  calc
    _ = ∑ i, ∑ j, D i j * ν.ex (event₂ a b i j) := by
      simp only [← Law.ex_const_mul, ← Law.ex_sum]
      refine ν.ex_congr fun v => ?_
      rw [sum_eq_single (v.val a)]
      · rw [sum_eq_single (v.val b)]
        · simp [event₂]
        · intro j _ hj
          simp [event₂, Ne.symm hj]
        · simp
      · intro i _ hi
        simp [event₂, Ne.symm hi]
      · simp
    _ ≤ _ := by
      simp only [sum_mul]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hall i j) (hD i j)

/-- A general estimate retaining the pair probability and row-sum scales. -/
theorem offdiag_scaled {ν : Law (A n)} {a b : Fin n} (hab : a ≠ b)
    {p : ℝ} (hp : 0 ≤ p)
    (hmix : ∀ i j, i ≠ j → ν.ex (event₂ a b i j) ≤ p)
    {A : ℝ} (hf : ∀ z i, 0 ≤ F z i)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ A) :
    ν.ex (fun v => Q F (v.val a) (v.val b)) ≤ (A * n) ^ 2 * p := by
  refine (pair_test (ν := ν) hab hp hmix (Q F) (Q_nonneg hf)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hp
  rw [sum_Q]
  refine Law.ex_le_const _ fun z => ?_
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hr := hrow z
  rw [ex_unif, Fintype.card_fin, div_le_iff₀ hn] at hr
  exact pow_le_pow_left₀ (sum_nonneg fun i _ => hf z i) hr 2

theorem offdiag_law {ν : Law (A n)} (hn : 2 ≤ n)
    (hmix : ∀ a b i j, a ≠ b → i ≠ j →
      ν.ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    {A : ℝ} (hf : ∀ z i, 0 ≤ F z i)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ A)
    {a b : Fin n} (hab : a ≠ b) :
    ν.ex (fun v => Q F (v.val a) (v.val b)) ≤ 4 * A ^ 2 := by
  refine (offdiag_scaled (ν := ν) hab (by positivity : 0 ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹)
    (fun i j hij => hmix a b i j hab hij) hf hrow).trans ?_
  have ht : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  have hd : 0 < (n : ℝ) - 1 := by linarith
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
    Nat.cast_sub (by omega), Nat.cast_one, ← mul_assoc, ← div_eq_mul_inv,
    div_le_iff₀ (mul_pos hd hn')]
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hn'.le (sq_nonneg A))]

variable {B : Finset (A n)} {μ : Babai.Law B} {ε : ℝ}

omit [NeZero n] in
theorem pair_upper (hmix : μ.Mixes (Tuples n 2) ε) (he : ε ≤ 1)
    (a b i j : Fin n) (hab : a ≠ b) (hij : i ≠ j) :
    (JointWords.words μ).ex (event₂ a b i j) ≤ 2 * (n.descFactorial 2 : ℝ)⁻¹ := by
  rw [JointWords.words_ex]
  have ht := (abs_le.mp (Babai.Law.mixes_iff.mp (hmix.weaken he)
    (pair a b hab) (pair i j hij))).2
  have hv : (fun v : A n => if v • pair a b hab = pair i j hij then (1:ℝ) else 0) =
      event₂ a b i j := by
    ext v
    simp only [pair_eq, event₂]
  erw [hv, tuple_card] at ht
  linarith only [ht]

theorem offdiag (hn : 2 ≤ n) (hmix : μ.Mixes (Tuples n 2) ε) (he : ε ≤ 1)
    {A : ℝ} (hf : ∀ z i, 0 ≤ F z i)
    (hrow : ∀ z, (unif (Fin n)).ex (F z) ≤ A)
    {a b : Fin n} (hab : a ≠ b) :
    (JointWords.words μ).ex (fun v => Q F (v.val a) (v.val b)) ≤ 4 * A ^ 2 :=
  offdiag_law hn (pair_upper hmix he) hf hrow hab

end Diameter250.Faster.Independent.StarPair
end
