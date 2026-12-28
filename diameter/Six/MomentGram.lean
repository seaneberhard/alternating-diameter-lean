import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Averaging the fourth-order diagrams before comparing the laws.
The finite version of paper.tex, lines 840–865. -/

noncomputable section
namespace Six.MomentGram
open Finset

abbrev Tuple (n q : ℕ) := Fin q ↪ Fin n
abbrev Pair (n q : ℕ) := Tuple n q × Tuple n q
abbrev Quad (n q : ℕ) := Pair n q × Pair n q

variable {n q : ℕ}

def fixed (g : Equiv.Perm (Fin n)) : ℕ := Fintype.card {x // g x = x}

def move (g : Equiv.Perm (Fin n)) (z : Tuple n q) : Tuple n q :=
  z.trans g.toEmbedding

@[simp] theorem move_apply (g : Equiv.Perm (Fin n)) (z : Tuple n q) (i : Fin q) :
    move g z i = g (z i) := rfl

def edge (g : Equiv.Perm (Fin n)) (z : Pair n q) : ℝ :=
  if z.2 = move g z.1 then 1 else 0

/-- The indicator of the quadruples (z,gz,z',gz'). -/
def T (g : Equiv.Perm (Fin n)) (z : Quad n q) : ℝ :=
  edge g z.1 * edge g z.2

private theorem agree_iff (g h : Equiv.Perm (Fin n)) (x : Fin n) :
    g x = h x ↔ (h⁻¹ * g) x = x := by
  change g x = h x ↔ h.symm (g x) = x
  exact h.symm_apply_eq.symm

private def agreeing (g h : Equiv.Perm (Fin n)) (q : ℕ) :
    {z : Tuple n q // move g z = move h z} ≃ (Fin q ↪ {x // (h⁻¹ * g) x = x}) where
  toFun z :=
    ⟨fun i ↦ ⟨z.1 i, (agree_iff g h _).mp (congrArg (fun u : Tuple n q => u i) z.2)⟩,
      fun _ _ e ↦ z.1.injective (congrArg Subtype.val e)⟩
  invFun z := ⟨⟨fun i ↦ (z i).1, fun _ _ e ↦ z.injective (Subtype.ext e)⟩, by
    apply Function.Embedding.ext
    intro i
    exact (agree_iff g h _).mpr (z i).2⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

private theorem edge_gram (g h : Equiv.Perm (Fin n)) (q : ℕ) :
    (∑ z : Pair n q, edge g z * edge h z) =
      ((fixed (h⁻¹ * g)).descFactorial q : ℝ) := by
  calc
    _ = ∑ z : Tuple n q, if move g z = move h z then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ => ?_
      simp [edge, eq_comm]
    _ = (Fintype.card {z : Tuple n q // move g z = move h z} : ℝ) := by
      rw [sum_boole, Fintype.card_subtype]
    _ = _ := by
      rw [Fintype.card_congr (agreeing g h q), Fintype.card_embedding_eq, Fintype.card_fin]
      rfl

/-- Each of the two independent source tuples takes its values in the same
fixed point set. In particular this identity also holds for q > n. -/
theorem gram_eq (g h : Equiv.Perm (Fin n)) (q : ℕ) :
    (∑ z : Quad n q, T g z * T h z) =
      ((fixed (h⁻¹ * g)).descFactorial q : ℝ) ^ 2 := by
  rw [Fintype.sum_prod_type, ← edge_gram g h q, sq, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun w _ => mul_mul_mul_comm _ _ _ _

theorem fixed_conj (X g : Equiv.Perm (Fin n)) :
    fixed (X * g * X⁻¹) = fixed g := by
  symm
  apply Fintype.card_congr
  exact {
    toFun := fun i => ⟨X i, by simp [Equiv.Perm.mul_apply, i.property]⟩
    invFun := fun j => ⟨X.symm j, by
      have e := j.property
      change X (g (X.symm j)) = j at e
      exact X.injective (e.trans (X.apply_symm_apply j).symm)⟩
    left_inv := fun i => Subtype.ext (X.symm_apply_apply i)
    right_inv := fun j => Subtype.ext (X.apply_symm_apply j)
  }

/-- Holding X fixed removes the conjugation from the Gram matrix. -/
theorem gram_draws (X Y Z : Equiv.Perm (Fin n)) (q : ℕ) :
    (∑ z : Quad n q, T (Y * X⁻¹) z * T (Z * X⁻¹) z) =
      ((fixed (Z⁻¹ * Y)).descFactorial q : ℝ) ^ 2 := by
  rw [gram_eq, mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc X Z⁻¹ Y, fixed_conj]

theorem gram_le (X Y Z : Equiv.Perm (Fin n)) (q : ℕ) {F : ℝ}
    (h : (fixed (Z⁻¹ * Y) : ℝ) ≤ F) :
    (∑ z : Quad n q, T (Y * X⁻¹) z * T (Z * X⁻¹) z) ≤ (F ^ q) ^ 2 := by
  rw [gram_draws]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (fixed (Z⁻¹ * Y) : ℝ) ^ q := by
      rw [← Nat.cast_pow]
      exact Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _)
    _ ≤ F ^ q := pow_le_pow_left₀ (by positivity) h _

variable {ι : Type*}

/-- The uniform mean of T over the possible second words in the fibre. -/
def average (J : Finset ι) (Y : ι → Equiv.Perm (Fin n)) (X : Equiv.Perm (Fin n))
    (z : Quad n q) : ℝ :=
  (∑ y ∈ J, T (Y y * X⁻¹) z) / (J.card : ℝ)

private theorem mean_square {Ω : Type*} [Fintype Ω] (J : Finset ι) (f : ι → Ω → ℝ) :
    (∑ z, ((∑ y ∈ J, f y z) / (J.card : ℝ)) ^ 2) =
    (∑ y ∈ J, ∑ t ∈ J, ∑ z, f y z * f t z) / (J.card : ℝ) ^ 2 := by
  simp only [div_pow, ← sum_div]
  congr 1
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem average_sq (J : Finset ι) (Y : ι → Equiv.Perm (Fin n)) (X : Equiv.Perm (Fin n))
    (q : ℕ) {F : ℝ} (hne : J.Nonempty)
    (hsep : ∀ y ∈ J, ∀ t ∈ J, y ≠ t → (fixed ((Y t)⁻¹ * Y y) : ℝ) ≤ F) :
    (∑ z : Quad n q, average J Y X z ^ 2) ≤
      (F ^ q) ^ 2 + ((n : ℝ) ^ q) ^ 2 / (J.card : ℝ) := by
  classical
  have hpos : 0 < (J.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hbound (y) (hy : y ∈ J) (t) (ht : t ∈ J) :
      (∑ z : Quad n q, T (Y y * X⁻¹) z * T (Y t * X⁻¹) z) ≤
        (F ^ q) ^ 2 + (if y = t then ((n : ℝ) ^ q) ^ 2 else 0) := by
    by_cases he : y = t
    · rw [ite_eq_left he]
      refine (gram_le X (Y y) (Y t) q (F := n) ?_).trans (le_add_of_nonneg_left (sq_nonneg _))
      apply Nat.cast_le.mpr
      exact (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le
    · rw [ite_eq_right he, add_zero]
      exact gram_le X _ _ q (hsep y hy t ht he)
  unfold average
  rw [mean_square, div_le_iff₀ (by positivity)]
  refine (sum_le_sum fun y hy => sum_le_sum fun t ht => hbound y hy t ht).trans ?_
  have hrow (y) (hy : y ∈ J) :
      (∑ t ∈ J, ((F ^ q) ^ 2 + (if y = t then ((n : ℝ) ^ q) ^ 2 else 0))) =
        (J.card : ℝ) * (F ^ q) ^ 2 + ((n : ℝ) ^ q) ^ 2 := by
    simp [sum_add_distrib, hy]
  rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

/-- The fourth tensor with respect to counting measure on the suffix space. -/
def fourth (u : Tuple n q → ℝ) (z : Quad n q) : ℝ :=
  (u z.1.1 * u z.1.2) * (u z.2.1 * u z.2.2)

def correlation (X Y : Equiv.Perm (Fin n)) (u : Tuple n q → ℝ) : ℝ :=
  ∑ z, u (move X z) * u (move Y z)

private def moveEquiv (X : Equiv.Perm (Fin n)) (q : ℕ) : Tuple n q ≃ Tuple n q where
  toFun := move X
  invFun := move X⁻¹
  left_inv z := by
    apply Function.Embedding.ext
    intro i
    exact X.symm_apply_apply (z i)
  right_inv z := by
    apply Function.Embedding.ext
    intro i
    exact X.apply_symm_apply (z i)

/-- The change of variables z ↦ Xz used in the joint estimate. -/
theorem correlation_edge (X Y : Equiv.Perm (Fin n)) (u : Tuple n q → ℝ) :
    correlation X Y u = ∑ z : Pair n q, (u z.1 * u z.2) * edge (Y * X⁻¹) z := by
  calc
    _ = ∑ z, u z * u (move (Y * X⁻¹) z) := by
      refine Fintype.sum_equiv (moveEquiv X q) _ _ fun z => ?_
      change u (move X z) * u (move Y z) = u (move X z) * u (move (Y * X⁻¹) (move X z))
      have e : move (Y * X⁻¹) (move X z) = move Y z := by
        apply Function.Embedding.ext
        intro i
        exact congrArg Y (X.symm_apply_apply (z i))
      rw [e]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun z _ => by simp [edge, mul_ite]

theorem correlation_sq (X Y : Equiv.Perm (Fin n)) (u : Tuple n q → ℝ) :
    correlation X Y u ^ 2 = ∑ z, fourth u z * T (Y * X⁻¹) z := by
  rw [correlation_edge, sq, sum_mul_sum, Fintype.sum_prod_type (f := fun z : Quad n q =>
    fourth u z * T (Y * X⁻¹) z)]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
  exact mul_mul_mul_comm _ _ _ _

variable {V : Type*} [Fintype V]

/-- Take w(v)=(μ(v)−ν(v))1_H(v) and u(v)(z)=φ(vz). -/
def delta (w : V → ℝ) (u : V → Tuple n q → ℝ) (z : Quad n q) : ℝ :=
  ∑ v, w v * fourth (u v) z

theorem delta_pair (X Y : Equiv.Perm (Fin n)) (w : V → ℝ) (u : V → Tuple n q → ℝ) :
    (∑ v, w v * correlation X Y (u v) ^ 2) =
      ∑ z, delta w u z * T (Y * X⁻¹) z := by
  simp only [correlation_sq, delta, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

/-- The comparison at a fixed first word and a fixed record. -/
theorem delta_average (X : Equiv.Perm (Fin n)) (J : Finset ι) (Y : ι → Equiv.Perm (Fin n))
    (w : V → ℝ) (u : V → Tuple n q → ℝ) :
    (∑ y ∈ J, ∑ v, w v * correlation X (Y y) (u v) ^ 2) / (J.card : ℝ) =
      ∑ z, delta w u z * average J Y X z := by
  simp only [delta_pair, average, ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]

variable {κ : Type*}

/-- A finite version of averaging before comparison (lines 847–865). The
outer draw t includes the masks, the record and X. The separation bound
only concerns pairs inside the same fibre. -/
theorem weighted_transfer (s : Finset κ) (p : κ → ℝ) (J : κ → Finset ι)
    (Y : ι → Equiv.Perm (Fin n)) (X : κ → Equiv.Perm (Fin n))
    (w : κ → V → ℝ) (u : V → Tuple n q → ℝ) {F M R : ℝ}
    (hp : ∀ t ∈ s, 0 ≤ p t) (htotal : ∑ t ∈ s, p t = 1)
    (hne : ∀ t ∈ s, (J t).Nonempty)
    (hsep : ∀ t ∈ s, ∀ y ∈ J t, ∀ y' ∈ J t, y ≠ y' →
      (fixed ((Y y')⁻¹ * Y y) : ℝ) ≤ F)
    (hrecip : ∑ t ∈ s, p t * ((J t).card : ℝ)⁻¹ ≤ R)
    (hmoment : ∑ t ∈ s, p t * ∑ z, delta (w t) u z ^ 2 ≤ M) :
    |∑ t ∈ s, p t * ((∑ y ∈ J t, ∑ v, w t v * correlation (X t) (Y y) (u v) ^ 2) /
        ((J t).card : ℝ))| ≤
      Real.sqrt (M * ((F ^ q) ^ 2 + ((n : ℝ) ^ q) ^ 2 * R)) := by
  apply Real.abs_le_sqrt
  simp only [delta_average]
  let f (t : κ) := p t * ∑ z, delta (w t) u z ^ 2
  let g (t : κ) := p t * ((F ^ q) ^ 2 + ((n : ℝ) ^ q) ^ 2 / ((J t).card : ℝ))
  have hf (t) (ht : t ∈ s) : 0 ≤ f t :=
    mul_nonneg (hp t ht) (sum_nonneg fun _ _ => sq_nonneg _)
  have hg (t) (ht : t ∈ s) : 0 ≤ g t :=
    mul_nonneg (hp t ht) (by positivity)
  have hg_sum : (∑ t ∈ s, g t) ≤ (F ^ q) ^ 2 + ((n : ℝ) ^ q) ^ 2 * R := by
    calc
      _ = (∑ t ∈ s, p t) * (F ^ q) ^ 2 +
          ((n : ℝ) ^ q) ^ 2 * (∑ t ∈ s, p t * ((J t).card : ℝ)⁻¹) := by
        rw [sum_mul, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        unfold g
        rw [div_eq_mul_inv, mul_add, mul_left_comm (p t)]
      _ ≤ _ := by
        rw [htotal, one_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hrecip (sq_nonneg _))
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul s hf hg ?_).trans
    (mul_le_mul hmoment hg_sum (sum_nonneg hg) ((sum_nonneg hf).trans hmoment))
  intro t ht
  unfold f g
  rw [mul_pow, mul_mul_mul_comm (p t), ← sq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (sum_mul_sq_le_sq_mul_sq univ (delta (w t) u) (average (J t) Y (X t))).trans ?_
  exact mul_le_mul_of_nonneg_left (average_sq (J t) Y (X t) q (hne t ht) (hsep t ht))
    (sum_nonneg fun _ _ => sq_nonneg _)

variable {P : Type*} [DecidableEq P]

theorem fixed_mul_comm (X Y : Equiv.Perm (Fin n)) : fixed (Y * X⁻¹) = fixed (X⁻¹ * Y) := by
  simpa [← mul_assoc] using fixed_conj X (X⁻¹ * Y)

theorem correlation_self (X : Equiv.Perm (Fin n)) (u : Tuple n q → ℝ) :
    correlation X X u = ∑ z, u z ^ 2 := by
  refine Fintype.sum_equiv (moveEquiv X q) _ _ fun z => ?_
  exact (sq _).symm

theorem correlation_reindex (X Y : Equiv.Perm (Fin n)) (u : Tuple n q → ℝ) :
    correlation X Y u = ∑ z, u z * u (move (Y * X⁻¹) z) := by
  rw [correlation_edge, Fintype.sum_prod_type]
  exact sum_congr rfl fun z _ => by simp [edge, mul_ite]

/-- The exact-prefix hypothesis is the fourth-moment estimate of lines
394–401 multiplied by the probability of that prefix. Here P is the type
of possible inverse prefixes and r(v) is the inverse prefix of v. -/
def SharpOnPrefixes (ν : V → ℝ) (r : V → P) (u : V → Tuple n q → ℝ) (F B : ℝ) : Prop :=
  ∀ a : P, ∀ g : Equiv.Perm (Fin n), (fixed g : ℝ) ≤ F →
    (∑ v with r v = a, ν v * (∑ z, u v z * u v (move g z)) ^ 2) ≤
      (∑ v with r v = a, ν v) * B

/-- A possibly dependent event H is a union of exact-prefix events. The
fibre J supplies a single diagonal draw. -/
theorem uniform_fibre (J : Finset ι) (Y : ι → Equiv.Perm (Fin n)) (x : ι)
    (ν : V → ℝ) (r : V → P) (H : Finset P) (u : V → Tuple n q → ℝ) {F A B : ℝ}
    (hx : x ∈ J) (hsep : ∀ y ∈ J, y ≠ x → (fixed ((Y x)⁻¹ * Y y) : ℝ) ≤ F)
    (hν : ∀ v, 0 ≤ ν v) (hunit : ∀ v, ∑ z, u v z ^ 2 ≤ 1)
    (hevent : ∑ v with r v ∈ H, ν v ≤ A)
    (hsharp : SharpOnPrefixes ν r u F B) (hB : 0 ≤ B) :
    (∑ y ∈ J, ∑ v with r v ∈ H, ν v * correlation (Y x) (Y y) (u v) ^ 2) /
      (J.card : ℝ) ≤ A * ((J.card : ℝ)⁻¹ + B) := by
  classical
  have hA : 0 ≤ A := (sum_nonneg fun v _ => hν v).trans hevent
  have hcard : 0 < (J.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
  have each (y) (hy : y ∈ J) :
      (∑ v with r v ∈ H, ν v * correlation (Y x) (Y y) (u v) ^ 2) ≤
        A * B + (if y = x then A else 0) := by
    by_cases he : y = x
    · rw [ite_eq_left he, he]
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hA hB))
      refine (sum_le_sum fun v _ => mul_le_of_le_one_right (hν v) ?_).trans hevent
      rw [correlation_self]
      exact pow_le_one₀ (sum_nonneg fun _ _ => sq_nonneg _) (hunit v)
    · rw [ite_eq_right he, add_zero]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hevent hB)
      simp only [correlation_reindex]
      rw [← sum_fiberwise_eq_sum_filter, ← sum_fiberwise_eq_sum_filter univ H r ν, sum_mul]
      refine sum_le_sum fun a _ => hsharp a _ ?_
      rw [fixed_mul_comm]
      exact hsep y hy he
  rw [div_le_iff₀ hcard]
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq' _ x, ite_eq_left hx]
  exact le_of_eq (by field_simp; ring)

/-- Joint estimate, through the comparison of the two means (lines
840–865). This uses the exact-prefix moment for the reference law, the
mean reciprocal fibre size, and the tensor discrepancy estimate. The
distribution of X within its fibre can be arbitrary. -/
theorem joint_estimate (s : Finset κ) (p : κ → ℝ) (J : κ → Finset ι)
    (Y : ι → Equiv.Perm (Fin n)) (x : κ → ι)
    (μ ν : V → ℝ) (r : V → P) (H : κ → Finset P) (u : V → Tuple n q → ℝ)
    {F M R A B : ℝ}
    (hp : ∀ t ∈ s, 0 ≤ p t) (htotal : ∑ t ∈ s, p t = 1)
    (hx : ∀ t ∈ s, x t ∈ J t)
    (hsep : ∀ t ∈ s, ∀ y ∈ J t, ∀ y' ∈ J t, y ≠ y' →
      (fixed ((Y y')⁻¹ * Y y) : ℝ) ≤ F)
    (hrecip : ∑ t ∈ s, p t * ((J t).card : ℝ)⁻¹ ≤ R)
    (hmoment : ∑ t ∈ s, p t * ∑ z,
      delta (fun v => if r v ∈ H t then μ v - ν v else 0) u z ^ 2 ≤ M)
    (hν : ∀ v, 0 ≤ ν v) (hunit : ∀ v, ∑ z, u v z ^ 2 ≤ 1)
    (hevent : ∀ t ∈ s, ∑ v with r v ∈ H t, ν v ≤ A)
    (hsharp : SharpOnPrefixes ν r u F B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑ t ∈ s, p t * ((∑ y ∈ J t, ∑ v with r v ∈ H t,
      μ v * correlation (Y (x t)) (Y y) (u v) ^ 2) / ((J t).card : ℝ))) ≤
      A * (R + B) + Real.sqrt (M * ((F ^ q) ^ 2 + ((n : ℝ) ^ q) ^ 2 * R)) := by
  let E (ρ : V → ℝ) := ∑ t ∈ s, p t * ((∑ y ∈ J t, ∑ v with r v ∈ H t,
      ρ v * correlation (Y (x t)) (Y y) (u v) ^ 2) / ((J t).card : ℝ))
  have ref : E ν ≤ A * (R + B) := by
    calc
      _ ≤ ∑ t ∈ s, p t * (A * (((J t).card : ℝ)⁻¹ + B)) := by
        refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hp t ht)
        exact uniform_fibre (J t) Y (x t) ν r (H t) u (hx t ht)
          (fun y hy hne => hsep t ht y hy (x t) (hx t ht) hne)
          hν hunit (hevent t ht) hsharp hB
      _ = A * ((∑ t ∈ s, p t * ((J t).card : ℝ)⁻¹) + (∑ t ∈ s, p t) * B) := by
        rw [sum_mul, ← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun t _ => by ring
      _ ≤ _ := by
        rw [htotal, one_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add hrecip le_rfl) hA
  have diff : E μ - E ν ≤ Real.sqrt (M * ((F ^ q) ^ 2 + ((n : ℝ) ^ q) ^ 2 * R)) := by
    have ht := weighted_transfer s p J Y (fun t => Y (x t))
      (fun t v => if r v ∈ H t then μ v - ν v else 0) u hp htotal
      (fun t h => ⟨x t, hx t h⟩) hsep hrecip hmoment
    refine (le_abs_self _).trans ?_
    convert ht using 2
    unfold E
    simp only [ite_mul, zero_mul, ← sum_filter, sub_mul, sum_sub_distrib, sub_div, mul_sub]
  exact (sub_le_iff_le_add'.mp diff).trans (add_le_add ref le_rfl)

/-- Explicit numerical absorption of the reciprocal and discrepancy
terms in lines 860–865. In this range 0.00009 q ≥ 1. -/
theorem joint_price {N a k : ℝ} (hN : 14 ≤ N) (ha : 0 ≤ a)
    (hlow : 11112 ≤ (q : ℝ)) (hhigh : (q : ℝ) ≤ 0.097 * k) :
    4 * a * (N ^ (-0.094 * k) + 2 * N ^ (-0.32299 * (q : ℝ))) +
      Real.sqrt (a ^ 2 * N ^ (-2 * (q : ℝ) - 0.0005 * k) *
        (((N ^ (0.677 : ℝ)) ^ q) ^ 2 + (N ^ q) ^ 2 * N ^ (-0.094 * k))) ≤
      a * N ^ (-0.3229 * (q : ℝ)) := by
  have hone : 1 ≤ N := by linarith only [hN]
  have hpos : 0 < N := zero_lt_one.trans_le hone
  let D := N ^ (-0.32299 * (q : ℝ))
  have hD : 0 ≤ D := (Real.rpow_pos_of_pos hpos _).le
  have hr : N ^ (-0.094 * k) ≤ D :=
    Real.rpow_le_rpow_of_exponent_le hone (by linarith only [hlow, hhigh])
  have h1 : N ^ (-2 * (q : ℝ) - 0.0005 * k) * ((N ^ (0.677 : ℝ)) ^ q) ^ 2 ≤ D ^ 2 := by
    unfold D
    rw [← Real.rpow_mul_natCast hpos.le _ q, ← Real.rpow_mul_natCast hpos.le,
      ← Real.rpow_add hpos, ← Real.rpow_mul_natCast hpos.le, Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hone (by linarith only [hlow,hhigh])
  have h2 : N ^ (-2 * (q : ℝ) - 0.0005 * k) * ((N ^ q) ^ 2 * N ^ (-0.094 * k)) ≤ D ^ 2 := by
    unfold D
    rw [← Real.rpow_natCast N q, ← Real.rpow_mul_natCast hpos.le,
      ← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_mul_natCast hpos.le,
      Nat.cast_ofNat]
    exact Real.rpow_le_rpow_of_exponent_le hone (by linarith only [hlow,hhigh])
  have he : Real.sqrt (a ^ 2 * N ^ (-2 * (q : ℝ) - 0.0005 * k) *
      (((N ^ (0.677 : ℝ)) ^ q) ^ 2 + (N ^ q) ^ 2 * N ^ (-0.094 * k))) ≤
      2 * a * D := by
    rw [Real.sqrt_le_iff, mul_assoc (a ^ 2), mul_add]
    refine ⟨by positivity, ?_⟩
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sq_nonneg a)).trans ?_
    nlinarith only [sq_nonneg (a * D)]
  have hfactor : 14 ≤ N ^ (0.00009 * (q : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hone
      (show (1 : ℝ) ≤ 0.00009 * (q : ℝ) by linarith only [hlow])
    rw [Real.rpow_one] at h
    exact hN.trans h
  calc
    _ ≤ 4 * a * (D + 2 * D) + 2 * a * D :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) (by positivity)) he
    _ = a * (14 * D) := by ring
    _ ≤ a * (N ^ (0.00009 * (q : ℝ)) * D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor hD) ha
    _ = _ := by
      unfold D
      rw [← Real.rpow_add hpos]
      congr 2
      ring

/-- The comparison with the stated savings, for a single test φ on
injective q-tuples. The event H depends on the inverse prefix of length b.
The remaining analytic inputs are the conditional fourth moment and the
marker estimate, in addition to separation, mask mass and fibre counting. -/
theorem trace_bound {b : ℕ} {a k : ℝ} (s : Finset κ) (p : κ → ℝ) (J : κ → Finset ι)
    (Y : ι → Equiv.Perm (Fin n)) (x : κ → ι)
    (μ ν : V → ℝ) (σ : V → Equiv.Perm (Fin n))
    (P₀ : Tuple n b) (H : κ → Finset (Tuple n b)) (φ : Tuple n q → ℝ)
    (hn : 14 ≤ (n : ℝ)) (ha : 0 ≤ a)
    (hlow : 11112 ≤ (q : ℝ)) (hhigh : (q : ℝ) ≤ 0.097 * k)
    (hp : ∀ t ∈ s, 0 ≤ p t) (htotal : ∑ t ∈ s, p t = 1)
    (hx : ∀ t ∈ s, x t ∈ J t)
    (hsep : ∀ t ∈ s, ∀ y ∈ J t, ∀ y' ∈ J t, y ≠ y' →
      (fixed ((Y y')⁻¹ * Y y) : ℝ) ≤ (n : ℝ) ^ (0.677 : ℝ))
    (hrecip : ∑ t ∈ s, p t * ((J t).card : ℝ)⁻¹ ≤ (n : ℝ) ^ (-0.094 * k))
    (hmoment : ∑ t ∈ s, p t * ∑ z,
      delta (fun v => if move (σ v)⁻¹ P₀ ∈ H t then μ v - ν v else 0)
        (fun v w => φ (move (σ v) w)) z ^ 2 ≤
      a ^ 2 * (n : ℝ) ^ (-2 * (q : ℝ) - 0.0005 * k))
    (hν : ∀ v, 0 ≤ ν v) (hunit : ∑ z, φ z ^ 2 ≤ 1)
    (hevent : ∀ t ∈ s, ∑ v with move (σ v)⁻¹ P₀ ∈ H t, ν v ≤ 4 * a)
    (hsharp : SharpOnPrefixes ν (fun v => move (σ v)⁻¹ P₀)
      (fun v z => φ (move (σ v) z)) ((n : ℝ) ^ (0.677 : ℝ))
      (2 * (n : ℝ) ^ (-0.32299 * (q : ℝ)))) :
    (∑ t ∈ s, p t * ((∑ y ∈ J t, ∑ v with move (σ v)⁻¹ P₀ ∈ H t,
      μ v * (∑ z, φ (move (σ v) (move (Y (x t)) z)) *
        φ (move (σ v) (move (Y y) z))) ^ 2) / ((J t).card : ℝ))) ≤
      a * (n : ℝ) ^ (-0.3229 * (q : ℝ)) := by
  refine (joint_estimate s p J Y x μ ν (fun v => move (σ v)⁻¹ P₀) H
    (fun v z => φ (move (σ v) z)) hp htotal hx hsep hrecip hmoment hν ?_
    hevent hsharp (by positivity) (by positivity)).trans (joint_price hn ha hlow hhigh)
  intro v
  exact (Fintype.sum_equiv (moveEquiv (σ v) q) _ (fun z => φ z ^ 2) fun _ => rfl).le.trans hunit

end Six.MomentGram
end
