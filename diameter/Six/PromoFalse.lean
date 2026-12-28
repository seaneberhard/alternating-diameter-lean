import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Six.PromoMeans

/-!
Wide tests and two conditionally independent narrow tests, paper.tex 3030–3054.
Fix the output letter z. An outcome of a wide test includes its word, shift
and training data. X denotes the class of inputs of period d. Narrow laws
may depend on all the wide outcomes through the selected union of cycles.
-/

noncomputable section
open Finset

namespace Six.PromoFalse

variable {t : ℕ} {Ω X : Type*} [Fintype Ω] [Fintype X]

/-- Independent wide tests, before any selection. -/
structure TestLaw (t : ℕ) (Ω X : Type*) [Fintype Ω] [Fintype X] where
  μ : Fin t → Ω → ℝ
  μ_nonneg : ∀ i w, 0 ≤ μ i w
  μ_sum : ∀ i, ∑ w, μ i w = 1
  p : Fin t → Ω → X → ℝ
  p_nonneg : ∀ i w x, 0 ≤ p i w x
  p_sum : ∀ i w, ∑ x, p i w x = 1

/-- The average in paper.tex 3044–3048. -/
abbrev factor {t : ℕ} (a : ℕ) (p : Fin t → ℝ) : ℝ :=
  Six.PromoMeans.factor a p

namespace TestLaw

variable (T : TestLaw t Ω X)

def mass (w : Fin t → Ω) : ℝ := ∏ i, T.μ i (w i)

def mean (i : Fin t) (x : X) : ℝ := ∑ w, T.μ i w * T.p i w x

def wide (I : Finset (Fin t)) (w : Fin t → Ω) (x : X) : ℝ :=
  ∏ i ∈ I, T.p i (w i) x

/-- Expected total over the inputs for one output z. -/
def total (f : (Fin t → Ω) → X → ℝ) : ℝ :=
  ∑ x, ∑ w, T.mass w * f w x

lemma mass_nonneg (w : Fin t → Ω) : 0 ≤ T.mass w :=
  prod_nonneg fun i _ => T.μ_nonneg i (w i)

lemma mass_sum : ∑ w, T.mass w = 1 := by
  unfold mass
  rw [← Fintype.prod_sum T.μ]
  simp [T.μ_sum]

lemma mean_nonneg (i : Fin t) (x : X) : 0 ≤ T.mean i x :=
  sum_nonneg fun w _ => mul_nonneg (T.μ_nonneg i w) (T.p_nonneg i w x)

lemma mean_sum (i : Fin t) : ∑ x, T.mean i x = 1 := by
  unfold mean
  rw [sum_comm]
  simp_rw [← mul_sum, T.p_sum, mul_one]
  exact T.μ_sum i

lemma wide_nonneg (I : Finset (Fin t)) (w : Fin t → Ω) (x : X) :
    0 ≤ T.wide I w x :=
  prod_nonneg fun i _ => T.p_nonneg i (w i) x

/-- Independence is used only on the unconditioned wide draws. -/
lemma expected_wide (I : Finset (Fin t)) (x : X) :
    ∑ w, T.mass w * T.wide I w x = ∏ i ∈ I, T.mean i x := by
  let f (i : Fin t) (u : Ω) := T.μ i u * (if i ∈ I then T.p i u x else 1)
  calc
    _ = ∑ w : Fin t → Ω, ∏ i, f i (w i) := by
      refine sum_congr rfl fun w _ => ?_
      simp only [f, prod_mul_distrib, mass, wide]
      rw [← prod_filter (fun i => i ∈ I) (fun i => T.p i (w i) x)]
      simp
    _ = ∏ i, ∑ u, f i u := (Fintype.prod_sum f).symm
    _ = ∏ i, if i ∈ I then T.mean i x else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ I <;> simp [f, h, mean, T.μ_sum]
    _ = _ := by
      rw [← prod_filter (fun i => i ∈ I) (fun i => T.mean i x)]
      simp

/-- Sum one wide probability over x, bounding the remaining means pointwise
by c = 3Δ. The selected coordinates I may be a proper subset of the tests. -/
theorem wide_bound {c : ℝ} (h : ∀ i x, T.mean i x ≤ c)
    {I : Finset (Fin t)} (hI : I.Nonempty) :
    T.total (T.wide I) ≤ c ^ (I.card - 1) := by
  obtain ⟨j, hj⟩ := hI
  unfold total
  simp_rw [T.expected_wide]
  calc
    _ ≤ ∑ x, c ^ (I.card - 1) * T.mean j x := by
      refine sum_le_sum fun x _ => ?_
      rw [← prod_erase_mul I (fun i => T.mean i x) hj]
      refine mul_le_mul_of_nonneg_right ?_ (T.mean_nonneg j x)
      calc
        _ ≤ ∏ _i ∈ I.erase j, c :=
          prod_le_prod₀ (fun i _ => T.mean_nonneg i x) fun i _ => h i x
        _ = _ := by rw [prod_const, card_erase_of_mem hj]
    _ = _ := by rw [← mul_sum, T.mean_sum, mul_one]

lemma total_mono {f g : (Fin t → Ω) → X → ℝ} (h : ∀ w x, f w x ≤ g w x) :
    T.total f ≤ T.total g :=
  sum_le_sum fun x _ => sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (h w x) (T.mass_nonneg w)

lemma total_scale (r : ℝ) (f : (Fin t → Ω) → X → ℝ) :
    T.total (fun w x => r * f w x) = r * T.total f := by
  unfold total
  simp_rw [mul_sum, mul_left_comm r (T.mass _)]

lemma total_sum {α : Type*} (S : Finset α) (f : α → (Fin t → Ω) → X → ℝ) :
    T.total (fun w x => ∑ i ∈ S, f i w x) = ∑ i ∈ S, T.total (f i) := by
  unfold total
  simp_rw [mul_sum]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Reading the two narrow means as a product is the expansion of the
conditional product law. The following identity applies separately at each
wide draw, even when the two laws depend on that draw. -/
lemma conditional_product {U V : Type*} [Fintype U] [Fintype V]
    (μ a : U → ℝ) (ν b : V → ℝ) :
    (∑ u, ∑ v, (μ u * ν v) * (a u * b v)) =
      (∑ u, μ u * a u) * (∑ v, ν v * b v) := by
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => mul_mul_mul_comm _ _ _ _

variable {A B : (Fin t → Ω) → X → ℝ} {D c : ℝ}

/-- Apply the two conditional bounds before removing the selection.
Here G may be a probability, a product of probabilities, or an indicator. -/
lemma narrow_bound (hD : 0 ≤ D)
    (hA : ∀ w x, 0 ≤ A w x ∧ A w x ≤ D)
    (hB : ∀ w x, 0 ≤ B w x ∧ B w x ≤ D)
    (G : (Fin t → Ω) → X → ℝ) (hG : ∀ w x, 0 ≤ G w x) :
    T.total (fun w x => A w x * B w x * G w x) ≤ D ^ 2 * T.total G := by
  rw [← T.total_scale]
  refine T.total_mono fun w x => mul_le_mul_of_nonneg_right ?_ (hG w x)
  rw [sq]
  exact mul_le_mul (hA w x).2 (hB w x).2 (hB w x).1 hD

/-- For large gcd, drop the wide factor and use the mass of one narrow
test and the pointwise bound for the other, conditionally on wide outcomes.
Set R to the list width for permitted pairs, or to one for probabilities. -/
theorem large_bound {R : ℝ} (hD : 0 ≤ D)
    (hA : ∀ w x, 0 ≤ A w x) (hR : ∀ w, ∑ x, A w x ≤ R)
    (hB : ∀ w x, 0 ≤ B w x ∧ B w x ≤ D)
    (G : (Fin t → Ω) → X → ℝ) (hG : ∀ w x, G w x ≤ 1) :
    T.total (fun w x => A w x * B w x * G w x) ≤ D * R := by
  have hmass : T.total A ≤ R := by
    unfold total
    rw [sum_comm]
    calc
      _ ≤ ∑ w, T.mass w * R := by
        refine sum_le_sum fun w _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hR w) (T.mass_nonneg w)
      _ = _ := by rw [← sum_mul, T.mass_sum, one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass hD)
  rw [← T.total_scale]
  refine T.total_mono fun w x => ?_
  calc
    _ ≤ A w x * B w x :=
      mul_le_of_le_one_right (mul_nonneg (hA w x) (hB w x).1) (hG w x)
    _ ≤ _ := by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hB w x).2 (hA w x)

/-- Paper.tex 3030–3040, small gcd. The permitted inputs may have undergone
arbitrary selection based on the wide data. Take K = n^(tβ), D = 3n^αΔ
and c = 3Δ. This gives K D² c^(t-1) per output letter. -/
theorem small_false [DecidableEq X] (ht : 0 < t)
    {K : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hwide : ∀ i x, T.mean i x ≤ c)
    (hA : ∀ w x, 0 ≤ A w x ∧ A w x ≤ D)
    (hB : ∀ w x, 0 ≤ B w x ∧ B w x ≤ D)
    (allowed : (Fin t → Ω) → Finset X)
    (haccept : ∀ w x, x ∈ allowed w → 1 ≤ K * T.wide univ w x) :
    T.total (fun w x => if x ∈ allowed w then A w x * B w x else 0) ≤
      K * D ^ 2 * c ^ (t - 1) := by
  have hI : (univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht⟩, mem_univ _⟩
  have hP := T.wide_bound hwide hI
  rw [card_univ, Fintype.card_fin] at hP
  calc
    _ ≤ T.total (fun w x => K * (A w x * B w x * T.wide univ w x)) := by
      refine T.total_mono fun w x => ?_
      rw [mul_left_comm K]
      have hn := mul_nonneg (hA w x).1 (hB w x).1
      split
      · exact le_mul_of_one_le_right hn (haccept w x ‹_›)
      · exact mul_nonneg hn (mul_nonneg hK (T.wide_nonneg _ _ _))
    _ = K * T.total (fun w x => A w x * B w x * T.wide univ w x) :=
      T.total_scale K _
    _ ≤ K * (D ^ 2 * T.total (T.wide univ)) :=
      mul_le_mul_of_nonneg_left (T.narrow_bound hD hA hB _ (T.wide_nonneg univ)) hK
    _ ≤ K * D ^ 2 * c ^ (t - 1) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hP (mul_nonneg hK (sq_nonneg D))

/-- The cost for a particular subset of wide tests, including the empty
subset (whose missing wide probability is replaced by a narrow one). -/
theorem subset_normalizer (hc : 0 ≤ c)
    (hwide : ∀ i x, T.mean i x ≤ c)
    (hA : ∀ w x, 0 ≤ A w x ∧ A w x ≤ c) (hsum : ∀ w, ∑ x, A w x ≤ 1)
    (hB : ∀ w x, 0 ≤ B w x ∧ B w x ≤ c)
    (I : Finset (Fin t)) :
    T.total (fun w x => A w x * B w x * T.wide I w x) ≤ c ^ (I.card + 1) := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · have h := T.large_bound hc (fun w x => (hA w x).1) hsum hB
      (T.wide ∅) (by simp [wide])
    simpa using h
  · refine le_trans (T.narrow_bound hc hA hB _ (T.wide_nonneg I)) ?_
    calc
      _ ≤ c ^ 2 * c ^ (I.card - 1) :=
        mul_le_mul_of_nonneg_left (T.wide_bound hwide hI) (sq_nonneg c)
      _ = _ := by
        have hpos := card_pos.mpr hI
        rw [← pow_add, show 2 + (I.card - 1) = I.card + 1 by omega]

/-- Paper.tex 3044–3054. After averaging over all subsets of a given
size, the same bound c^(a+1) holds per output letter with small gcd. -/
theorem small_normalizer {a : ℕ} (ha : a ≤ t) (hc : 0 ≤ c)
    (hwide : ∀ i x, T.mean i x ≤ c)
    (hA : ∀ w x, 0 ≤ A w x ∧ A w x ≤ c) (hsum : ∀ w, ∑ x, A w x ≤ 1)
    (hB : ∀ w x, 0 ≤ B w x ∧ B w x ≤ c) :
    T.total (fun w x => A w x * B w x * factor a (fun i => T.p i (w i) x)) ≤
        c ^ (a + 1) := by
  let S := (univ : Finset (Fin t)).powersetCard a
  let f (I : Finset (Fin t)) (w : Fin t → Ω) (x : X) := A w x * B w x * T.wide I w x
  have hcard : ((t.choose a : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos ha).ne'
  have hsum' : ∑ I ∈ S, T.total (f I) ≤ (t.choose a : ℝ) * c ^ (a + 1) := by
    calc
      _ ≤ ∑ _I ∈ S, c ^ (a + 1) := by
        refine sum_le_sum fun I hI => ?_
        have h := T.subset_normalizer hc hwide hA hsum hB I
        rw [(mem_powersetCard.mp hI).2] at h
        exact h
      _ = _ := by simp [S, card_powersetCard]
  calc
    _ = T.total (fun w x => (t.choose a : ℝ)⁻¹ * ∑ I ∈ S, f I w x) := by
      apply congrArg T.total
      funext w x
      unfold factor Six.PromoMeans.factor Six.PromoMeans.choices
      rw [mul_left_comm (A w x * B w x), mul_sum (s := S) (a := A w x * B w x)]
      rfl
    _ = (t.choose a : ℝ)⁻¹ * ∑ I ∈ S, T.total (f I) := by
      rw [T.total_scale, T.total_sum S f]
    _ ≤ (t.choose a : ℝ)⁻¹ * ((t.choose a : ℝ) * c ^ (a + 1)) :=
      mul_le_mul_of_nonneg_left hsum' (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := inv_mul_cancel_left₀ hcard _

end TestLaw

variable {Z : Type*} [Fintype Z] {ρ : Z → ℝ} {Δ : ℝ}

/-- Sum a bound for a fixed output over both gcd ranges. Each of the
two summands on the right can then be estimated on the full set. -/
lemma split_bound {f : Z → ℝ} {C M : ℝ}
    (hρ : ∀ z, 0 ≤ ρ z) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hsmall : ∀ z, ρ z < Δ → f z ≤ M)
    (hlarge : ∀ z, Δ ≤ ρ z → f z ≤ C * ρ z) :
    ∑ z, f z ≤ C * (∑ z, ρ z) + (Fintype.card Z : ℝ) * M := by
  calc
    _ ≤ ∑ z, (C * ρ z + M) := by
      refine sum_le_sum fun z _ => ?_
      rcases lt_or_ge (ρ z) Δ with h | h
      · exact (hsmall z h).trans (le_add_of_nonneg_left (mul_nonneg hC (hρ z)))
      · exact (hlarge z h).trans (le_add_of_nonneg_right hM)
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]

variable (T : Z → TestLaw t Ω X) {A B : Z → (Fin t → Ω) → X → ℝ}

/-- Paper.tex 3030–3040. Use ρ z = gcd(d,e)/d and Δ = n^(f-δ).
The coefficient of the second term equals the bound in line 3037 when
K = n^(tβ), R = n^α. The first term uses the full gcd sum. -/
theorem false_sum [DecidableEq X] (ht : 0 < t)
    {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hρ : ∀ z, 0 ≤ ρ z) (hΔ : 0 ≤ Δ)
    (hwide : ∀ z i x, (T z).mean i x ≤ 3 * max (ρ z) Δ)
    (hA : ∀ z w x, 0 ≤ A z w x ∧ A z w x ≤ R * (3 * max (ρ z) Δ))
    (hsum : ∀ z w, ∑ x, A z w x ≤ R)
    (hB : ∀ z w x, 0 ≤ B z w x ∧ B z w x ≤ R * (3 * max (ρ z) Δ))
    (allowed : Z → (Fin t → Ω) → Finset X)
    (haccept : ∀ z w x, x ∈ allowed z w → 1 ≤ K * (T z).wide univ w x) :
    (∑ z, (T z).total (fun w x =>
      if x ∈ allowed z w then A z w x * B z w x else 0)) ≤
        3 * R ^ 2 * (∑ z, ρ z) +
          (Fintype.card Z : ℝ) * (K * R ^ 2 * (3 * Δ) ^ (t + 1)) := by
  apply split_bound (Δ := Δ) hρ (by positivity) (by positivity)
  · intro z h
    have hw := hwide z
    have ha := hA z
    have hb := hB z
    simp_rw [max_eq_right h.le] at hw ha hb
    refine ((T z).small_false ht hK (by positivity) hw ha hb _ (haccept z)).trans_eq ?_
    rw [mul_pow, mul_assoc K, mul_assoc, ← pow_add,
      show 2 + (t - 1) = t + 1 by omega, ← mul_assoc]
  · intro z h
    have hb := hB z
    simp_rw [max_eq_left h] at hb
    have hpos : 0 ≤ R * (3 * ρ z) := mul_nonneg hR (mul_nonneg (by norm_num) (hρ z))
    have b := (T z).large_bound hpos (fun w x => (hA z w x).1) (hsum z) hb
      (fun w x => if x ∈ allowed z w then 1 else 0) (by intro w x; split <;> norm_num)
    rw [show R * (3 * ρ z) * R = 3 * R ^ 2 * ρ z by ring] at b
    simpa only [mul_ite, mul_one, mul_zero] using b

/-- Paper.tex 3050–3054. A finite normaliser bound before estimating
the divisor sum or passing to exponents. It also holds when a = t = 0. -/
theorem normalizer_sum {a : ℕ} (ha : a ≤ t)
    (hρ : ∀ z, 0 ≤ ρ z) (hΔ : 0 ≤ Δ)
    (hwide : ∀ z i x, (T z).mean i x ≤ 3 * max (ρ z) Δ)
    (hA : ∀ z w x, 0 ≤ A z w x ∧ A z w x ≤ 3 * max (ρ z) Δ)
    (hsum : ∀ z w, ∑ x, A z w x ≤ 1)
    (hB : ∀ z w x, 0 ≤ B z w x ∧ B z w x ≤ 3 * max (ρ z) Δ) :
    (∑ z, (T z).total (fun w x =>
      A z w x * B z w x * factor a (fun i => (T z).p i (w i) x))) ≤
        3 * (∑ z, ρ z) + (Fintype.card Z : ℝ) * (3 * Δ) ^ (a + 1) := by
  apply split_bound (Δ := Δ) hρ (by norm_num) (by positivity)
  · intro z h
    have hw := hwide z
    have hA' := hA z
    have hB' := hB z
    simp_rw [max_eq_right h.le] at hw hA' hB'
    exact (T z).small_normalizer ha (by positivity) hw hA' (hsum z) hB'
  · intro z h
    have hb := hB z
    simp_rw [max_eq_left h] at hb
    have hpos : 0 ≤ 3 * ρ z := mul_nonneg (by norm_num) (hρ z)
    rw [← mul_one (3 * ρ z)]
    refine (T z).large_bound hpos (fun w x => (hA z w x).1) (hsum z) hb _ ?_
    intro w x
    refine Six.PromoMeans.factor_le_one ha _ (fun i => (T z).p_nonneg i (w i) x) ?_
    intro i
    rw [← (T z).p_sum i (w i)]
    exact single_le_sum (fun y _ => (T z).p_nonneg i (w i) y) (mem_univ x)

/-- A conditional narrow test for each value of the wide data W. -/
structure Narrow (W U X Z : Type*) [Fintype U] where
  μ : W → U → ℝ
  μ_nonneg : ∀ w u, 0 ≤ μ w u
  μ_sum : ∀ w, ∑ u, μ w u = 1
  accepts : Z → W → U → Finset X

namespace Narrow

variable {W U V : Type*} [Fintype W] [Fintype U] [Fintype V]
variable (P : Narrow W U X Z) (Q : Narrow W V X Z)
    (m : W → ℝ) (allowed : Z → W → Finset X)

/-- Expectation under the wide law and two independent conditional narrow laws. -/
def joint (f : W → U → V → ℝ) : ℝ :=
  ∑ w, m w * ∑ u, ∑ v, P.μ w u * Q.μ w v * f w u v

omit [Fintype X] [Fintype Z] in
lemma joint_sum {Y : Type*} [Fintype Y] (f : Y → W → U → V → ℝ) :
    P.joint Q m (fun w u v => ∑ y, f y w u v) = ∑ y, P.joint Q m (f y) := by
  unfold joint
  rw [sum_comm (s := (univ : Finset Y))]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_sum, sum_comm (s := (univ : Finset Y))]
  refine congrArg (m w * ·) (sum_congr rfl fun u _ => ?_)
  simp_rw [mul_sum]
  exact sum_comm

variable [DecidableEq X]

/-- Conditional acceptance probability for one proposed pair. -/
def prob (z : Z) (w : W) (x : X) : ℝ :=
  ∑ u, P.μ w u * (if x ∈ P.accepts z w u then 1 else 0)

omit [Fintype X] [Fintype Z] [Fintype W] in
lemma prob_nonneg (z : Z) (w : W) (x : X) : 0 ≤ P.prob z w x := by
  refine sum_nonneg fun u _ => mul_nonneg (P.μ_nonneg w u) ?_
  split <;> norm_num

omit [Fintype Z] [Fintype W] in
lemma prob_sum {R : ℝ} (z : Z) (w : W)
    (h : ∀ u, ((P.accepts z w u).card : ℝ) ≤ R) :
    ∑ x, P.prob z w x ≤ R := by
  unfold prob
  rw [sum_comm]
  calc
    _ ≤ ∑ u, P.μ w u * R := by
      refine sum_le_sum fun u _ => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (P.μ_nonneg w u)
      simpa using h u
    _ = _ := by rw [← sum_mul, P.μ_sum, one_mul]

/-- The actual list of outputs surviving the three requirements for input x. -/
def answers (w : W) (u : U) (v : V) (x : X) : Finset Z :=
  univ.filter fun z =>
    x ∈ allowed z w ∧ x ∈ P.accepts z w u ∧ x ∈ Q.accepts z w v

/-- Finite double count for paper.tex 3035. All outputs share the same
wide draw. The narrow laws and selection may both depend on that draw. -/
theorem expected_size
    (P : Narrow (Fin t → Ω) U X Z) (Q : Narrow (Fin t → Ω) V X Z)
    (m : (Fin t → Ω) → ℝ) (allowed : Z → (Fin t → Ω) → Finset X)
    (hm : ∀ z w, (T z).mass w = m w) :
    P.joint Q m (fun w u v => ∑ x, ((P.answers Q allowed w u v x).card : ℝ)) =
      ∑ z, (T z).total (fun w x =>
        if x ∈ allowed z w then P.prob z w x * Q.prob z w x else 0) := by
  let f (z : Z) (x : X) (w : Fin t → Ω) (u : U) (v : V) : ℝ :=
    if x ∈ allowed z w ∧ x ∈ P.accepts z w u ∧ x ∈ Q.accepts z w v then 1 else 0
  have e (w : Fin t → Ω) (u : U) (v : V) (x : X) :
      ((P.answers Q allowed w u v x).card : ℝ) = ∑ z, f z x w u v := by
    simp [answers, f]
  unfold TestLaw.total
  simp_rw [e]
  rw [P.joint_sum Q m (fun x w u v => ∑ z, f z x w u v), sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [P.joint_sum Q m (fun z => f z x)]
  refine sum_congr rfl fun z _ => ?_
  unfold joint
  refine sum_congr rfl fun w _ => ?_
  rw [hm]
  apply congrArg (m w * ·)
  by_cases hw : x ∈ allowed z w
  · simp only [hw, ↓reduceIte]
    unfold prob
    rw [← TestLaw.conditional_product]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hu : x ∈ P.accepts z w u <;> simp [f, hw, hu]
  · simp [f, hw]

/-- The expectation of the number of actual surviving pairs, with the wide
test allowed to select the laws of both narrow tests. -/
theorem list_bound
    (P : Narrow (Fin t → Ω) U X Z) (Q : Narrow (Fin t → Ω) V X Z)
    (m : (Fin t → Ω) → ℝ) (allowed : Z → (Fin t → Ω) → Finset X)
    (hm : ∀ z w, (T z).mass w = m w)
    (ht : 0 < t) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hρ : ∀ z, 0 ≤ ρ z) (hΔ : 0 ≤ Δ)
    (hwide : ∀ z i x, (T z).mean i x ≤ 3 * max (ρ z) Δ)
    (hP : ∀ z w x, P.prob z w x ≤ R * (3 * max (ρ z) Δ))
    (hwidth : ∀ z w u, ((P.accepts z w u).card : ℝ) ≤ R)
    (hQ : ∀ z w x, Q.prob z w x ≤ R * (3 * max (ρ z) Δ))
    (haccept : ∀ z w x, x ∈ allowed z w → 1 ≤ K * (T z).wide univ w x) :
    P.joint Q m (fun w u v => ∑ x, ((P.answers Q allowed w u v x).card : ℝ)) ≤
        3 * R ^ 2 * (∑ z, ρ z) +
          (Fintype.card Z : ℝ) * (K * R ^ 2 * (3 * Δ) ^ (t + 1)) := by
  rw [expected_size T P Q m allowed hm]
  exact false_sum T ht hR hK hρ hΔ hwide
    (fun z w x => ⟨P.prob_nonneg z w x, hP z w x⟩)
    (fun z w => P.prob_sum z w (hwidth z w))
    (fun z w x => ⟨Q.prob_nonneg z w x, hQ z w x⟩) allowed haccept

end Narrow

/-- Width truncation in paper.tex 3040. -/
def trim (B : ℝ) (L : X → Finset Z) (x : X) : Finset Z :=
  if ((L x).card : ℝ) ≤ B then L x else ∅

omit [Fintype X] [Fintype Z] in
theorem trim_width {B : ℝ} (hB : 0 ≤ B) (L : X → Finset Z) (x : X) :
    ((trim B L x).card : ℝ) ≤ B := by
  unfold trim
  split
  · assumption
  · simpa using hB

variable [DecidableEq Z]

def certified (answer : X → Z) (L : X → Finset Z) : Finset X :=
  univ.filter fun x => answer x ∈ L x

omit [Fintype Z] in
theorem trim_loss (answer : X → Z) (L : X → Finset Z) {B : ℝ} :
    B * (((certified answer L).card : ℝ) - (certified answer (trim B L)).card) ≤
      ∑ x, ((L x).card : ℝ) := by
  have e (S : X → Finset Z) :
      ((certified answer S).card : ℝ) = ∑ x, if answer x ∈ S x then (1 : ℝ) else 0 := by
    simp [certified]
  rw [e, e, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : ((L x).card : ℝ) ≤ B
  · simp [trim, hx]
  · by_cases ha : answer x ∈ L x
    · simpa [trim, hx, ha] using (lt_of_not_ge hx).le
    · simp [trim, hx, ha]

namespace Narrow

variable {W U V : Type*} [Fintype W] [Fintype U] [Fintype V]
variable (P : Narrow W U X Z) (Q : Narrow W V X Z)
    (m : W → ℝ) (allowed : Z → W → Finset X)

omit [Fintype X] [Fintype Z] [DecidableEq Z] in
lemma joint_mono (hm : ∀ w, 0 ≤ m w) {f g : W → U → V → ℝ}
    (h : ∀ w u v, f w u v ≤ g w u v) :
    P.joint Q m f ≤ P.joint Q m g := by
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (hm w)
  exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h w u v) (mul_nonneg (P.μ_nonneg w u) (Q.μ_nonneg w v))

/-- After truncation the expected loss of true successes is at most the
expected number of pairs divided by the cap. The latter can be estimated
by `list_bound`; this statement remains valid without any independence
between selection and the narrow laws. -/
theorem certified_after_trim [DecidableEq X] (hm : ∀ w, 0 ≤ m w)
    (answer : X → Z) {B : ℝ} (hB : 0 < B) {M : ℝ}
    (hcount : P.joint Q m (fun w u v => ∑ x,
      ((P.answers Q allowed w u v x).card : ℝ)) ≤ M) :
    P.joint Q m (fun w u v =>
      ((certified answer (P.answers Q allowed w u v)).card : ℝ)) - M / B ≤
    P.joint Q m (fun w u v =>
      ((certified answer (trim B (P.answers Q allowed w u v))).card : ℝ)) := by
  rw [sub_le_comm, le_div_iff₀ hB, mul_comm]
  have h := (P.joint_mono Q m hm (fun w u v =>
    trim_loss (B := B) answer (P.answers Q allowed w u v))).trans hcount
  unfold joint at *
  simp only [mul_sub, sum_sub_distrib, mul_sum, mul_left_comm B] at h ⊢
  exact h

/-- Expected true hits before pruning. Taking the same conditional law in
both narrow tests gives the square used by the cycle selection argument. -/
theorem expected_certified [DecidableEq X] (answer : X → Z) :
    P.joint Q m (fun w u v =>
      ((certified answer (P.answers Q allowed w u v)).card : ℝ)) =
    ∑ w, m w * ∑ x, if x ∈ allowed (answer x) w then
        P.prob (answer x) w x * Q.prob (answer x) w x else 0 := by
  let f (x : X) (w : W) (u : U) (v : V) : ℝ :=
    if x ∈ allowed (answer x) w ∧ x ∈ P.accepts (answer x) w u ∧
       x ∈ Q.accepts (answer x) w v then 1 else 0
  have e (w : W) (u : U) (v : V) :
      ((certified answer (P.answers Q allowed w u v)).card : ℝ) =
        ∑ x, f x w u v := by simp [certified, answers, f]
  simp_rw [e]
  rw [P.joint_sum Q m f]
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset W))]
  refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  apply congrArg (m w * ·)
  by_cases hw : x ∈ allowed (answer x) w
  · simp only [hw, ↓reduceIte]
    unfold prob
    rw [← TestLaw.conditional_product]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hu : x ∈ P.accepts (answer x) w u <;> simp [f, hw, hu]
  · simp [f, hw]

end Narrow
end Six.PromoFalse
