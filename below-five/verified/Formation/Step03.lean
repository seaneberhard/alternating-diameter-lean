import Formation.Step02
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/MomentPrice.lean -/
/-!
Paper, lines 423–437. First sum over the size of the shared fixed set.
Bernoulli's inequality keeps the effect of removing p letters and of
the free arrows below a factor of two, even before relaxing 0.323.
-/

noncomputable section
open Finset Real
namespace Six.MomentPrice

variable {n p q F : ℕ}

private theorem bernoulli {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hq : (q:ℝ)*x ≤ 1/2) : (1+x)^q ≤ 2 := by
  have lower : (1/2:ℝ) ≤ (1 + -x)^q := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith only [hx'] : -2 ≤ -x) q)
    linarith only [hq]
  have a : 0 ≤ (1+x)*(1 + -x) :=
    mul_nonneg (by positivity) (by linarith only [hx'])
  have b : (1+x)*(1 + -x) ≤ 1 := by linarith only [sq_nonneg x]
  have h := mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ (1+x)^q)
  rw [← mul_pow] at h
  linarith only [h.trans (pow_le_one₀ a b)]

/-- The exact binomial expansion bounds the contribution of all possible
common fixed sets. -/
theorem binomial {N : ℕ} {a : ℝ} (h : F ≤ N) (ha : 0 ≤ a) :
    (∑ s ∈ range (q+1), (F.choose s:ℝ) * ((q.choose s : ℝ) / (N.choose s:ℝ)) *
      a^(q-s)) ≤ ((F:ℝ)/N + a)^q := by
  rw [add_pow]
  apply sum_le_sum
  intro s _
  have h' := mul_le_mul_of_nonneg_right (Six.MomentPlacement.choose_ratio_le_pow h s)
    (by positivity : 0 ≤ a^(q-s) * (q.choose s:ℝ))
  convert h' using 1 <;> ring

/-- A finite version with the full exponent 0.323. -/
theorem price_strong (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hf : (F:ℝ) ≤ (n:ℝ)^(677/1000:ℝ)) :
    (∑ s ∈ range (q+1), (F.choose s:ℝ) * ((q.choose s : ℝ) / ((n-p).choose s:ℝ)) *
      (n:ℝ)^(-(43/100:ℝ)*((q-s:ℕ):ℝ))) ≤ 2 * (n:ℝ)^(-(323/1000:ℝ)*(q:ℝ)) := by
  have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  let u := (n:ℝ)^(-(1/10:ℝ))
  let a := (n:ℝ)^(-(323/1000:ℝ))
  have un : 0 ≤ u := Real.rpow_nonneg np.le _
  have an : 0 ≤ a := Real.rpow_nonneg np.le _
  have small : (n:ℝ)^(-(1/100:ℝ)) ≤ 1/10 := by
    rw [Real.rpow_neg np.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) large
  have us : u ≤ 1/10 :=
    (Real.rpow_le_rpow_of_exponent_le one
      (by norm_num : -(1/10:ℝ) ≤ -(1/100:ℝ))).trans small
  have au : a ≤ u :=
    Real.rpow_le_rpow_of_exponent_le one (by norm_num : -(323/1000:ℝ) ≤ -(1/10:ℝ))
  have qu : (q:ℝ)*u ≤ 1/10 := by
    refine (mul_le_mul_of_nonneg_right hq un).trans (le_trans ?_ small)
    unfold u
    rw [← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have pu : (p:ℝ) ≤ u*n := by
    unfold u
    rw [← Real.rpow_add_one np.ne']
    exact hp.trans (Real.rpow_le_rpow_of_exponent_le one (by norm_num))
  have fa : (F:ℝ) ≤ a*n := by
    unfold a
    rw [← Real.rpow_add_one np.ne']
    exact hf.trans (Real.rpow_le_rpow_of_exponent_le one (by norm_num))
  have up := mul_le_mul_of_nonneg_right us np.le
  have pn : p < n := by
    have : (p:ℝ) < n := by linarith only [pu, up, np]
    exact_mod_cast this
  have fn : F ≤ n-p := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sub pn.le]
    linarith only [fa, mul_le_mul_of_nonneg_right au np.le, pu, up, np]

  have factor : (n:ℝ) ≤ (1+2*u)*((n-p:ℕ):ℝ) := by
    rw [Nat.cast_sub pn.le]
    linarith only [mul_le_mul_of_nonneg_left pu (by positivity : 0 ≤ 1+2*u),
      mul_nonneg (mul_nonneg un np.le) (by linarith only [us] : 0 ≤ 1-2*u)]
  have fixed : (F:ℝ) / (n-p:ℕ) ≤ a*(1+2*u) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt pn) : (0:ℝ) < (n-p:ℕ)), mul_assoc]
    exact fa.trans (mul_le_mul_of_nonneg_left factor an)
  have free : (n:ℝ)^(-(43/100:ℝ)) ≤ a*u := by
    unfold a u
    rw [← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have power : (1+3*u)^q ≤ 2 :=
    bernoulli (by positivity) (by linarith only [us]) (by linarith only [qu])
  simp_rw [Real.rpow_mul_natCast np.le]
  refine (binomial fn (by positivity)).trans ?_
  calc
    _ ≤ (a * (1+3*u))^q :=
      pow_le_pow_left₀ (by positivity) (by linarith only [fixed,free]) _
    _ ≤ 2 * a^q := by
      rw [mul_pow, mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left power (by positivity)

theorem price (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hf : (F:ℝ) ≤ (n:ℝ)^(677/1000:ℝ)) :
    (∑ s ∈ range (q+1), (F.choose s:ℝ) * ((q.choose s : ℝ) / ((n-p).choose s:ℝ)) *
      (n:ℝ)^(-(43/100:ℝ)*((q-s:ℕ):ℝ))) ≤ 2 * (n:ℝ)^(-0.32299*(q:ℝ)) := by
  refine (price_strong hn large hp hq hf).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

/-- Group a signed sum by the cardinality of the common set. The bound
applies even when the fixed alphabet has fewer than q letters. -/
theorem sum_by_card {α : Type*} (A : Finset α) (f : Finset α → ℝ) (g : ℕ → ℝ)
    (vanish : ∀ D, q < D.card → f D = 0)
    (bound : ∀ D, D ⊆ A → D.card ≤ q → f D ≤ g D.card) :
    (∑ D ∈ A.powerset, f D) ≤ ∑ s ∈ range (q+1), (A.card.choose s:ℝ) * g s := by
  classical
  let S := A.powerset.filter (fun D => D.card ≤ q)
  have eq : (∑ D ∈ S, f D) = ∑ D ∈ A.powerset, f D :=
    sum_subset (filter_subset _ _) fun D h hh => vanish D
      (lt_of_not_ge (fun le => hh (mem_filter.mpr ⟨h,le⟩)))
  have hmap : ∀ D ∈ S, D.card ∈ range (q+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [← eq, ← sum_fiberwise_of_maps_to hmap f]
  refine sum_le_sum fun s hs => ?_
  have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
  have fibre : (S.filter (fun D => D.card = s)) = A.powersetCard s := by
    ext D
    simp only [S, mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hs'⟩,h.2⟩⟩
  rw [fibre, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun D hD => ?_
  obtain ⟨hd,he⟩ := mem_powersetCard.mp hD
  exact (bound D hd (he.le.trans hs')).trans_eq (congrArg g he)

theorem total {α : Type*} (A : Finset α) (f : Finset α → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hf : (A.card:ℝ) ≤ (n:ℝ)^(677/1000:ℝ))
    (vanish : ∀ D, q < D.card → f D = 0)
    (bound : ∀ D, D ⊆ A → D.card ≤ q → f D ≤
      b * ((q.choose D.card:ℝ) / ((n-p).choose D.card:ℝ)) *
        (n:ℝ)^(-(43/100:ℝ)*((q-D.card:ℕ):ℝ))) :
    (∑ D ∈ A.powerset, f D) ≤ b * (2 * (n:ℝ)^(-0.32299*(q:ℝ))) := by
  let g (s : ℕ) := b * ((q.choose s:ℝ) / ((n-p).choose s:ℝ)) *
    (n:ℝ)^(-(43/100:ℝ)*((q-s:ℕ):ℝ))
  refine (sum_by_card A f g vanish bound).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price hn large hp hq hf) hb)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by unfold g; ring)

end Six.MomentPrice
end
end

section
/- Six/MomentGram.lean -/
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
end

section
/- Six/MomentSharp.lean -/
/-!
# The conditional fourth moment

Paper, lines 391–438 and 840–865. Group the expanded square by the size of the
set of common fixed letters and use the conditional law of their image.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading
open Six.MomentArrow Six.MomentDisintegrate Six.MomentSplit
open scoped Classical
namespace Six.MomentSharp

variable {n q p k : ℕ} {C : Finset (A n)} {ν : Law C}
  {P R : Tuples n p} {u : Tuples n q → ℝ} {T : Equiv.Perm (Fin n)}

theorem scale (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    {s : ℕ} (hs : s ≤ q) : Scale n (p+s) (q-s) := by
  refine ⟨hn,large,?_,(Nat.cast_le.mpr (Nat.sub_le _ _)).trans hq⟩
  rw [Nat.cast_add]
  linarith only [hp,hq,Nat.cast_le (α:=ℝ) |>.mpr hs]


/-- Sum both placements and every possible ordered image of a fixed set D. -/
theorem fixed_set (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (hfix : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(677/1000:ℝ))
    (D : Finset (Fin n)) (hD : D ⊆ loops T univ) (hd : D.card ≤ q)
    (size : Scale n (p+D.card) (q-D.card)) :
    fibre P R u T D ν ≤ ν.prob (fun v => v • R = P) *
      ((q.choose D.card:ℝ) / ((n-p).choose D.card:ℝ)) *
      (n:ℝ)^(-(43/100:ℝ)*((q-D.card:ℕ):ℝ)) := by
  by_cases dis : ∀ i, R i ∉ D
  · rw [MomentSplit.split P R u T ν D dis]
    refine (sum_le_sum fun Y hY => MomentJoint.sum_joint exacts big (by omega) P R hu off T Y
      (mem_filter.mp hY).2 dis hD hd size hfix).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (placement_bound exacts P R D u (by omega) dis norm)
      (by positivity)
  rw [fibre_zero P R u T ν off D dis]
  exact mul_nonneg (mul_nonneg (ν.prob_nonneg _) (by positivity)) (by positivity)

/-- The conditional fourth-moment bound, multiplied by the probability of the prefix. -/
theorem pair (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (P R : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (hfix : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(677/1000:ℝ)) :
    ν.mean (fun v => bit (v • R = P) *
      (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2) ≤
      ν.prob (fun v => v • R = P) * (2 * (n:ℝ)^(-0.32299*(q:ℝ))) := by
  rw [MomentSplit.expand]
  refine MomentPrice.total _ _ (ν.prob_nonneg _) hn large hp hq hfix
    (fibre_large P R u T ν) ?_
  exact fun D sub hd => fixed_set exacts big room P R hu norm off T hfix D sub hd
    (scale hn large hp hq hd)

open Vtlean.NonVN
private theorem uniform_orbit13 (G X : Type) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (tr : MulAction.IsPretransitive G X) :
    (Law.uniform (univ_nonempty (α := G))).Mixes X 0 := by
  intro f _ x
  change |unif (fun g : G => f (g • x)) - unif f| ≤ 0 * unif f
  rw [unif_orbit, sub_self, abs_zero, zero_mul]

/-- The uniform law on the alternating group has the requisite tuple marginals. -/
theorem exact_unif (room : 2*k+2 ≤ n) :
    ∀ h ≤ 2*k, (Law.uniform (univ_nonempty (α:=A n))).Mixes (Tuples n h) 0 := by
  intro h hh
  exact uniform_orbit13 (A n) (Tuples n h) (transitive (by omega))

open Six.MomentGram

theorem comparison (ν : Law C) (P R : Tuples n p) (f : A n → ℝ) :
    ν.mean (fun v => bit (v • R = P) * f v) =
      ∑ v with move v.val⁻¹ P = R, ν.weight v * f v := by
  rw [ν.weighted, sum_filter]
  have h (v : A n) : move v.val⁻¹ P = R ↔ v • R = P := by
    change v⁻¹ • P = R ↔ _
    exact inv_smul_eq_iff.trans eq_comm
  refine Eq.trans (b:=∑ v, ν.weight v * (bit (v • R = P) * f v)) ?_ ?_
  · exact sum_subset (subset_univ _) fun v _ hv => by rw [ν.weight_off hv, zero_mul]
  · refine sum_congr rfl fun v _ => ?_
    by_cases hv : v • R = P
    · rw [bit_yes hv,one_mul,ite_eq_left ((h v).mpr hv)]
    · rw [bit_no hv,zero_mul,mul_zero,ite_eq_right (mt (h v).mp hv)]

theorem comparison_prob (ν : Law C) (P R : Tuples n p) :
    ν.prob (fun v => v • R = P) = ∑ v with move v.val⁻¹ P = R, ν.weight v := by
  simpa only [Law.prob,mul_one] using comparison ν P R (fun _ => 1)

/-- The exact input to the averaged-diagram argument follows from the fourth moment. -/
theorem sharpOnPrefixes (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (P : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    SharpOnPrefixes ν.weight (fun v => move v.val⁻¹ P)
      (fun v z => u (move v.val z)) ((n : ℝ) ^ (0.677 : ℝ))
      (2 * (n : ℝ) ^ (-0.32299 * (q : ℝ))) := by
  intro R T hfix
  have eq : (loops T univ).card = MomentGram.fixed T := by
    unfold loops MomentGram.fixed
    rw [Fintype.card_subtype]
  have bound : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(677/1000:ℝ) := by
    rw [eq,show (677/1000:ℝ) = 0.677 by norm_num]
    exact hfix
  have ht := pair exacts big room hn large hp hq P R hu norm off T bound
  rw [comparison_prob,comparison ν P R
    (fun v => (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2)] at ht
  exact ht


/-- No exactness or parity hypothesis remains for the actual uniform alternating law. -/
theorem sharp_uniform
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (P : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    SharpOnPrefixes (Law.uniform (univ_nonempty (α:=A n))).weight (fun v => move v.val⁻¹ P)
      (fun v z => u (move v.val z)) ((n : ℝ) ^ (0.677 : ℝ))
      (2 * (n : ℝ) ^ (-0.32299 * (q : ℝ))) := by
  let k := p+4*q+1
  have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  have big : 4*k ≤ n := by
    let x := (n:ℝ)^(87/10000:ℝ)
    have xp : 1 ≤ x := one_le_rpow one (by norm_num)
    have width : 100 * x ≤ n := by
      have a : (100:ℝ) ≤ ((n:ℝ)^(1/100:ℝ))^2 := by
        nlinarith only [large,sq_nonneg ((n:ℝ)^(1/100:ℝ)-10)]
      refine (mul_le_mul_of_nonneg_right a (zero_le_one.trans xp)).trans ?_
      unfold x
      rw [sq,← rpow_add np,← rpow_add np]
      exact rpow_le_self_of_one_le one (by norm_num)
    have b : (4:ℝ) * ((p:ℝ) + 4*q+1) ≤ n := by linarith only [hp,hq,xp,width]
    unfold k
    exact_mod_cast b
  have hk : 1 ≤ k := by unfold k; omega
  exact sharpOnPrefixes (exact_unif (by omega : 2*k+2 ≤ n)) big (by unfold k; omega)
    hn large hp hq P hu norm off

end Six.MomentSharp
end
end

section
/- Six/MomentWideSharp.lean -/
/-!
# The conditional fourth moment

Paper, lines 1066–1086, 2502–2505 and 3230. Group the expanded square by the size of the
set of common fixed letters and use the conditional law of their image.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading
open Six.MomentArrow (loops)
open Six.MomentWideArrow Six.MomentDisintegrate Six.MomentSplit
open scoped Classical
namespace Six.MomentWideSharp

variable {n q p k : ℕ} {C : Finset (A n)} {ν : Law C}
  {P R : Tuples n p} {u : Tuples n q → ℝ} {T : Equiv.Perm (Fin n)}

theorem scale (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(244/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    {s : ℕ} (hs : s ≤ q) : Scale n (p+s) (q-s) := by
  refine ⟨hn,large,?_,(Nat.cast_le.mpr (Nat.sub_le _ _)).trans hq⟩
  rw [Nat.cast_add]
  linarith only [hp,hq,Nat.cast_le (α:=ℝ) |>.mpr hs]


/-- Sum both placements and every possible ordered image of a fixed set D. -/
theorem fixed_set (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (hfix : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(545/1000:ℝ))
    (D : Finset (Fin n)) (hD : D ⊆ loops T univ) (hd : D.card ≤ q)
    (size : Scale n (p+D.card) (q-D.card)) :
    fibre P R u T D ν ≤ ν.prob (fun v => v • R = P) *
      ((q.choose D.card:ℝ) / ((n-p).choose D.card:ℝ)) *
      (n:ℝ)^(-(4546/10000:ℝ)*((q-D.card:ℕ):ℝ)) := by
  by_cases dis : ∀ i, R i ∉ D
  · rw [MomentSplit.split P R u T ν D dis]
    refine (sum_le_sum fun Y hY => MomentWideFibre.sum_joint exacts big (by omega) P R hu off T Y
      (mem_filter.mp hY).2 dis hD hd size hfix).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (placement_bound exacts P R D u (by omega) dis norm)
      (by positivity)
  rw [fibre_zero P R u T ν off D dis]
  exact mul_nonneg (mul_nonneg (ν.prob_nonneg _) (by positivity)) (by positivity)



theorem total {α : Type*} (A : Finset α) (f : Finset α → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (hf : (A.card:ℝ) ≤ (n:ℝ)^(545/1000:ℝ))
    (vanish : ∀ D, q < D.card → f D = 0)
    (bound : ∀ D, D ⊆ A → D.card ≤ q → f D ≤
      b * ((q.choose D.card:ℝ) / ((n-p).choose D.card:ℝ)) *
        (n:ℝ)^(-(4546/10000:ℝ)*((q-D.card:ℕ):ℝ))) :
    (∑ D ∈ A.powerset, f D) ≤ b * (n:ℝ)^(-0.4545*(q:ℝ)) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  have small : 10 * (n:ℝ)^(545/1000:ℝ) ≤ n := by
    refine (mul_le_mul_of_nonneg_right large (by positivity)).trans ?_
    rw [← rpow_add np]
    exact rpow_le_self_of_one_le one (by norm_num)
  have ph : (p:ℝ) ≤ (n:ℝ)^(545/1000:ℝ) := hp.trans
    (rpow_le_rpow_of_exponent_le one (by norm_num))
  have pn : p ≤ n := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [np,small,ph])
  have den : (n:ℝ)/2 ≤ ((n-p:ℕ):ℝ) := by
    rw [Nat.cast_sub pn]
    linarith only [np,small,ph]
  have fits : A.card ≤ n-p := Nat.cast_le (α:=ℝ) |>.mp (by linarith only [np,small,hf,den])
  have ratio : (A.card:ℝ) / (n-p:ℕ) ≤ 2 * (n:ℝ)^(-(455/1000:ℝ)) := by
    refine (div_le_div₀ (by positivity) hf (by positivity) den).trans_eq ?_
    rw [div_div_eq_mul_div,mul_comm (2:ℝ),← div_mul_eq_mul_div,
      ← rpow_sub_one np.ne',show (545/1000:ℝ)-1 = -(455/1000:ℝ) by norm_num]
  have comp : (A.card:ℝ) / (n-p:ℕ) + (n:ℝ)^(-(4546/10000:ℝ)) ≤ (n:ℝ)^(-0.4545:ℝ) := by
    have r := rpow_le_rpow_of_exponent_le one
      (show -(455/1000:ℝ) ≤ -(4546/10000:ℝ) by norm_num)
    have s := mul_le_mul_of_nonneg_right large
      (show 0 ≤ (n:ℝ)^(-(4546/10000:ℝ)) by positivity)
    rw [← rpow_add np] at s
    have z := rpow_le_rpow_of_exponent_le one
      (show 1/100000 + -(4546/10000:ℝ) ≤ -0.4545 by norm_num)
    linarith only [ratio,r,s,z,show 0 ≤ (n:ℝ)^(-(4546/10000:ℝ)) by positivity]
  let g (s : ℕ) := b * ((q.choose s:ℝ) / ((n-p).choose s:ℝ)) *
    (n:ℝ)^(-(4546/10000:ℝ)*((q-s:ℕ):ℝ))
  refine (MomentPrice.sum_by_card A f g vanish bound).trans ?_
  rw [rpow_mul_natCast np.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((MomentPrice.binomial fits (by positivity : 0 ≤ (n:ℝ)^(-(4546/10000:ℝ)))).trans
      (pow_le_pow_left₀ (by positivity) comp q)) hb)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by unfold g; rw [rpow_mul_natCast np.le]; ring)
/-- The conditional fourth-moment bound, multiplied by the probability of the prefix. -/
theorem pair (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(244/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (P R : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (hfix : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(545/1000:ℝ)) :
    ν.mean (fun v => bit (v • R = P) *
      (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2) ≤
      ν.prob (fun v => v • R = P) * ((n:ℝ)^(-0.4545*(q:ℝ))) := by
  rw [MomentSplit.expand]
  refine total _ _ (ν.prob_nonneg _) hn large hp hfix
    (fibre_large P R u T ν) ?_
  exact fun D sub hd => fixed_set exacts big room P R hu norm off T hfix D sub hd
    (scale hn large hp hq hd)

open Six.MomentSharp (exact_unif comparison comparison_prob)
open Six.MomentGram
/-- The exact input to the averaged-diagram argument follows from the fourth moment. -/
theorem sharpOnPrefixes (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(244/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (P : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    SharpOnPrefixes ν.weight (fun v => move v.val⁻¹ P)
      (fun v z => u (move v.val z)) ((n : ℝ) ^ (0.545 : ℝ))
      ((n : ℝ) ^ (-0.4545 * (q : ℝ))) := by
  intro R T hfix
  have eq : (loops T univ).card = MomentGram.fixed T := by
    unfold loops MomentGram.fixed
    rw [Fintype.card_subtype]
  have bound : ((loops T univ).card:ℝ) ≤ (n:ℝ)^(545/1000:ℝ) := by
    rw [eq,show (545/1000:ℝ) = 0.545 by norm_num]
    exact hfix
  have ht := pair exacts big room hn large hp hq P R hu norm off T bound
  rw [comparison_prob,comparison ν P R
    (fun v => (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2)] at ht
  exact ht


/-- No exactness or parity hypothesis remains for the actual uniform alternating law. -/
theorem sharp_uniform
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100000:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(244/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(244/10000:ℝ))
    (P : Tuples n p) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u) :
    SharpOnPrefixes (Law.uniform (univ_nonempty (α:=A n))).weight (fun v => move v.val⁻¹ P)
      (fun v z => u (move v.val z)) ((n : ℝ) ^ (0.545 : ℝ))
      ((n : ℝ) ^ (-0.4545 * (q : ℝ))) := by
  let k := p+4*q+1
  have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  have big : 4*k ≤ n := by
    let x := (n:ℝ)^(244/10000:ℝ)
    have xp : 1 ≤ x := one_le_rpow one (by norm_num)
    have width : 100 * x ≤ n := by
      have a : (100:ℝ) ≤ ((n:ℝ)^(1/100000:ℝ))^2 := by
        nlinarith only [large,sq_nonneg ((n:ℝ)^(1/100000:ℝ)-10)]
      refine (mul_le_mul_of_nonneg_right a (zero_le_one.trans xp)).trans ?_
      unfold x
      rw [sq,← rpow_add np,← rpow_add np]
      exact rpow_le_self_of_one_le one (by norm_num)
    have b : (4:ℝ) * ((p:ℝ) + 4*q+1) ≤ n := by linarith only [show (p:ℝ) ≤ x from hp,show (q:ℝ) ≤ x from hq,xp,width]
    unfold k
    exact_mod_cast b
  have hk : 1 ≤ k := by unfold k; omega
  exact sharpOnPrefixes (exact_unif (by omega : 2*k+2 ≤ n)) big (by unfold k; omega)
    hn large hp hq P hu norm off

#print axioms sharp_uniform
end Six.MomentWideSharp
end
end

section
/- Six/MomentMarkers.lean -/
/-!
# The joint estimate with a prescribed second block
Paper lines 802–839. The first block alone contributes a marker kernel.
The elementary splitting and ordered-fraction arguments adapt
`Reduction.ReadBlock` and `Reduction.ReadPlainTail`.
-/
noncomputable section

open Finset Real
namespace Six.MomentMarkers

variable {n f i k q h : ℕ}

private abbrev slots (m r : ℕ) : ℝ := m.descFactorial r

private lemma slots_pos {m r : ℕ} (hr : r ≤ m) : 0 < slots m r :=
  Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hr)

/-- The probability that a uniform f-set contains a specified letters
and misses b others, with all a+b letters distinct. -/
private def prescribed (n f a b : ℕ) : ℝ :=
  slots f a * slots (n-f) b / slots n (a+b)

private lemma slots_step (n a : ℕ) :
    slots n (a+1) = ((n:ℝ)-a)*slots n a := by
  unfold slots
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  rcases le_or_gt a n with h|h
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero, mul_zero, mul_zero]

/-- Split on whether the next distinct letter belongs to the set. -/
private lemma prescribed_step {n f a b : ℕ} (hf : f ≤ n) (h : a+b+1 ≤ n) :
    prescribed n f a b = prescribed n f (a+1) b + prescribed n f a (b+1) := by
  unfold prescribed
  rw [show a+1+b = a+b+1 by omega, show a+(b+1) = a+b+1 by omega, ← add_div,
    div_eq_div_iff (slots_pos (show a+b ≤ n by omega)).ne' (slots_pos h).ne',
    slots_step n (a+b), slots_step f a, slots_step (n-f) b, Nat.cast_sub hf, Nat.cast_add]
  ring

/-- Classify the extra marked letters by their exact set of misses. -/
private lemma marked {n f p : ℕ} (hf : f ≤ n) (S : Finset (Fin p))
    (a b : ℕ) (h : a+b+S.card ≤ n) :
    prescribed n f a b =
      ∑ A ∈ S.powerset, prescribed n f (a+S.card-A.card) (b+A.card) := by
  induction S using Finset.induction_on generalizing a b with
  | empty => simp
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx] at h
    rw [sum_powerset_insert hx, card_insert_of_notMem hx, prescribed_step hf (by omega),
      ih (a+1) b (by omega), ih a (b+1) (by omega)]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro A _
      rw [show a+1+S.card = a+(S.card+1) by omega]
    · apply sum_congr rfl
      intro A hA
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hA) hx),
        show a+(S.card+1)-(A.card+1) = a+S.card-A.card by omega,
        show b+1+A.card = b+(A.card+1) by omega]

/-- Ordered sampling without replacement. The probability becomes zero
once the number of requested letters exceeds the size of the target set. -/
private theorem ordered_fraction {f : ℕ} (hf : f ≤ n) (s : ℕ) (hs : s ≤ n) :
    slots f s / slots n s ≤ ((f:ℝ)/n)^s := by
  induction s with
  | zero => simp [slots]
  | succ s ih =>
    have step (a : ℕ) : slots a (s+1) = ((a-s:ℕ):ℝ) * slots a s := by
      simp only [slots,Nat.descFactorial_succ,Nat.cast_mul]
    rw [step, step, mul_div_mul_comm, pow_succ']
    have ratio : ((f-s:ℕ):ℝ) / ((n-s:ℕ):ℝ) ≤ (f:ℝ)/n := by
      by_cases h : s ≤ f
      · rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)),
          Nat.cast_sub h, Nat.cast_sub (by omega : s ≤ n)]
        linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) (Nat.cast_nonneg (α:=ℝ) s)]
      rw [Nat.sub_eq_zero_of_le (by omega : f ≤ s), Nat.cast_zero, zero_div]
      positivity
    exact mul_le_mul ratio (ih (by omega)) (by unfold slots; positivity) (by positivity)

/-- The probability of `2*i-s` specified successes, before the extra draws. -/
def kernel (n f i s : ℕ) : ℝ :=
  (f.descFactorial (2*i-s) : ℝ) / n.descFactorial (2*i-s)

/-- Probability of exactly the prescribed pattern on the extra draws,
including the initial successes. The denominator is independent of the mark. -/
def coeff (n f i b : ℕ) : ℝ :=
  (f.descFactorial (2*i-b) : ℝ) * (n-f).descFactorial b / n.descFactorial (2*i)

theorem coeff_nonneg (n f i b : ℕ) : 0 ≤ coeff n f i b := by
  unfold coeff
  positivity

/-- Exact decomposition by marked positions, including impossible events. -/
theorem expansion (hf : f ≤ n) (hi : 2*i ≤ n) (S : Finset (Fin i)) :
    kernel n f i S.card = ∑ M ∈ S.powerset, coeff n f i M.card := by
  have size : S.card ≤ i := by simpa using card_le_univ S
  have h := marked hf S (2*i-S.card) 0 (by omega)
  rw [show 2*i-S.card+S.card = 2*i by omega] at h
  simp only [Nat.zero_add, prescribed, Nat.add_zero, slots, Nat.descFactorial_zero,
    Nat.cast_one, mul_one] at h
  refine h.trans (sum_congr rfl ?_)
  intro M hM
  have := card_le_card (mem_powerset.mp hM)
  unfold coeff
  rw [show 2*i-M.card+M.card = 2*i by omega]

theorem kernel_le (hf : f ≤ n) (hi : 2*i ≤ n) (s : ℕ) :
    kernel n f i s ≤ ((f:ℝ)/n)^(2*i-s) :=
  ordered_fraction hf _ (by omega)

/-- A coefficient is dominated by the sum for its own mark set. -/
theorem coeff_le (hf : f ≤ n) (hi : 2*i ≤ n) (M : Finset (Fin i)) :
    coeff n f i M.card ≤ ((f:ℝ)/n)^(2*i-M.card) := by
  refine le_trans ?_ (kernel_le hf hi M.card)
  rw [expansion hf hi]
  exact single_le_sum (f := fun T : Finset (Fin i) => coeff n f i T.card)
    (fun _ _ => coeff_nonneg _ _ _ _) (mem_powerset.mpr (Subset.refl _))

theorem coeff_mass (hf : f ≤ n) (hi : 2*i ≤ n) :
    (∑ M : Finset (Fin i), coeff n f i M.card) ≤ ((f:ℝ)/n)^i := by
  have h := kernel_le hf hi (univ : Finset (Fin i)).card
  rw [expansion hf hi, card_univ, Fintype.card_fin, show 2*i-i = i by omega] at h
  simpa using h

theorem coeff_scaled (hf : f ≤ n) (hp : 0 < f) (hi : 2*i ≤ n) (M : Finset (Fin i)) :
    coeff n f i M.card ≤ (((f:ℝ)/n)^i)^2 * ((n:ℝ)/f)^M.card := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (hp.trans_le hf)
  have hpos : 0 < (f:ℝ) / n := div_pos (Nat.cast_pos.mpr hp) hn
  have hM : M.card ≤ i := by simpa using card_le_univ M
  refine (coeff_le hf hi M).trans_eq ?_
  rw [show (n:ℝ)/f = ((f:ℝ)/n)⁻¹ by rw [inv_div], inv_pow, ← div_eq_mul_inv,
    eq_div_iff (pow_pos hpos _).ne', ← pow_add, ← pow_mul,
    show 2*i-M.card+M.card = i*2 by omega]

/-! ### Numerical estimates for the three ranges (lines 820–839) -/

/-- The variable `w` is `(1+p-c)k`. The two alternatives cover steps I–II
and III–IV respectively. The allowed rounding errors are one place each. -/
structure Scale (n f i k h q : ℕ) : Prop where
  big : 100000 ≤ k
  room : 2*k ≤ n
  small : (k:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)
  huge : 8 ≤ (n:ℝ)^(1/100000:ℝ)
  fit : f ≤ n
  many : (n:ℝ)^(499999/1000000:ℝ) ≤ f
  degree : h ≤ k
  rounded : ∃ w : ℝ, w ≤ k/2 ∧ w + q ≤ h + 1 ∧
    194/1000*w ≤ q ∧ (q:ℝ) ≤ 194/1000*w + 1 ∧
    (((i:ℝ) ≤ 1/2*k ∧ 32/100*k ≤ w) ∨ ((i:ℝ) ≤ 5899/10000*k ∧ 3759/10000*k ≤ w))

namespace Scale

variable (s : Scale n f i k h q)
include s

theorem one : 1 ≤ (n:ℝ) := by
  have := s.big
  have := s.room
  exact_mod_cast (show 1 ≤ n by omega)

theorem pos : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one s.one

theorem fpos : 0 < f :=
  Nat.cast_pos.mp ((rpow_pos_of_pos s.pos _).trans_le s.many)

theorem i_le : i ≤ k := by
  obtain ⟨w,_,_,_,_,cases⟩ := s.rounded
  suffices (i:ℝ) ≤ k by exact_mod_cast this
  rcases cases with ⟨hi,_⟩ | ⟨hi,_⟩ <;> linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem q_bounds : 6000 ≤ (q:ℝ) ∧ (q:ℝ) ≤ (k:ℝ)/10 := by
  obtain ⟨w,hmax,_,hlo,hhi,cases⟩ := s.rounded
  have hk : 100000 ≤ (k:ℝ) := by exact_mod_cast s.big
  rcases cases with ⟨_,hmin⟩ | ⟨_,hmin⟩ <;> constructor <;> linarith

theorem savings :
    2*(q:ℝ)+k/1000 ≤ 4912/10000*((h:ℝ)-4*q) + 965/1000*q ∧
    2*(q:ℝ)+k/1000 ≤ 4912/10000*((h:ℝ)-2*q) ∧
    2*(q:ℝ)+k/1000 ≤ 9912/10000*(h:ℝ) - 500001/1000000*i := by
  obtain ⟨w,_,hh,_,hhi,cases⟩ := s.rounded
  have hk : 100000 ≤ (k:ℝ) := by exact_mod_cast s.big
  rcases cases with ⟨hi,hmin⟩ | ⟨hi,hmin⟩ <;> refine ⟨?_,?_,?_⟩ <;>
    linarith only [hi,hmin,hk,hh,hhi]

private theorem width : 8*(k:ℝ) ≤ (n:ℝ)^(871/100000:ℝ) := by
  refine (mul_le_mul s.huge s.small (by positivity) (by positivity)).trans ?_
  rw [← rpow_add s.pos]
  exact rpow_le_rpow_of_exponent_le s.one (by norm_num)

theorem ratios :
    2*(i:ℝ)/f ≤ (n:ℝ)^(-(4912/10000:ℝ)) ∧
    2*(i:ℝ)/n ≤ (n:ℝ)^(-(9912/10000:ℝ)) ∧
    (n:ℝ)/f ≤ (n:ℝ)^(500001/1000000:ℝ) := by
  have hi : 2*(i:ℝ) ≤ (n:ℝ)^(871/100000:ℝ) := by
    refine le_trans ?_ s.width
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr s.i_le, Nat.cast_nonneg (α:=ℝ) k]
  have hf := rpow_pos_of_pos s.pos (499999/1000000)
  refine ⟨?_,?_,?_⟩
  · refine (div_le_div₀ (by positivity) hi hf s.many).trans ?_
    rw [← rpow_sub s.pos]
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)
  · refine (div_le_div_of_nonneg_right hi s.pos.le).trans ?_
    rw [← Real.rpow_sub_one s.pos.ne']
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)
  · refine (div_le_div_of_nonneg_left s.pos.le hf s.many).trans ?_
    conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
    rw [← rpow_sub s.pos]
    exact rpow_le_rpow_of_exponent_le s.one (by norm_num)

/-- The square-test pattern factor on the remaining letters. -/
theorem pattern {b : ℕ} (hb : b+2*q ≤ h) :
    (8*(q:ℝ))^(4*q+2) / (n-(k-h)-b).descFactorial q ≤
      (n:ℝ)^(-(965/1000:ℝ)*q) := by
  have hq := s.q_bounds
  have hr := s.room
  have hd := s.degree
  have hqk : (q:ℝ) ≤ k := by exact_mod_cast (show q ≤ k by omega)
  have hh : (8*(q:ℝ))^(4*q+2) ≤ ((n:ℝ)^(871/100000:ℝ))^(4*q+2) :=
    pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hqk (by norm_num)).trans s.width) _
  have lower : ((n:ℝ)/2)^q ≤ ((n-(k-h)-b).descFactorial q:ℝ) := by
    calc
      _ ≤ (((n-(k-h)-b+1-q:ℕ):ℝ))^q := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
        exact_mod_cast (show n ≤ (n-(k-h)-b+1-q)*2 by omega)
      _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial (n-(k-h)-b) q
  have np := s.pos
  have u : (n:ℝ)^(1-1/100000:ℝ) ≤ (n:ℝ)/2 := by
    rw [rpow_sub np, rpow_one]
    exact div_le_div_of_nonneg_left np.le (by norm_num) (by linarith only [s.huge])
  have lo := (pow_le_pow_left₀ (by positivity) u q).trans lower
  refine (div_le_div₀ (by positivity) hh (by positivity) lo).trans ?_
  rw [← rpow_mul_natCast np.le, ← rpow_mul_natCast np.le, ← rpow_sub np]
  apply rpow_le_rpow_of_exponent_le s.one
  push_cast
  linarith only [hq.1]

end Scale

def precision (n k : ℕ) : ℝ := (n:ℝ)^(-(k:ℝ))

def tail (n k q : ℕ) : ℝ := (n:ℝ)^(-2*(q:ℝ)-k/1000)

namespace Scale

variable (s : Scale n f i k h q)
include s

theorem precision_price :
    precision n k * ((n:ℝ)/f)^i ≤ tail n k q := by
  unfold precision tail
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) s.ratios.2.2 i) (by positivity)).trans ?_
  rw [← rpow_mul_natCast s.pos.le, ← rpow_add s.pos]
  apply rpow_le_rpow_of_exponent_le s.one
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr s.i_le, s.q_bounds.2, Nat.cast_nonneg (α:=ℝ) k]

theorem probability_price {b : ℕ} (hb : b ≤ i) (high : h < b+2*q) :
    ((n:ℝ)/f)^b * (2*(i:ℝ)/n)^(min h b) ≤ tail n k q := by
  have np := s.pos
  unfold tail
  rcases le_or_gt b h with small | large
  · rw [min_eq_right small, ← mul_pow, mul_comm ((n:ℝ)/f), div_mul_div_cancel₀ np.ne']
    refine (pow_le_pow_left₀ (by positivity) s.ratios.1 b).trans ?_
    rw [← rpow_mul_natCast np.le]
    have x : (h:ℝ) ≤ b+2*q := by exact_mod_cast high.le
    exact rpow_le_rpow_of_exponent_le s.one (by linarith only [x,s.savings.2.1])
  · rw [min_eq_left large.le]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) s.ratios.2.2 b)
      (pow_le_pow_left₀ (by positivity) s.ratios.2.1 h) (by positivity) (by positivity)).trans ?_
    rw [← rpow_mul_natCast np.le, ← rpow_mul_natCast np.le, ← rpow_add np]
    exact rpow_le_rpow_of_exponent_le s.one
      (by linarith only [Nat.cast_le (α:=ℝ) |>.mpr hb, s.savings.2.2])

theorem square_price {b : ℕ} (high : h < b+4*q) (room : b+2*q ≤ h) :
    ((n:ℝ)/f)^b * (2*(i:ℝ)/n)^b *
      ((8*(q:ℝ))^(4*q+2) / (n-(k-h)-b).descFactorial q + precision n k) ≤
        2 * tail n k q := by
  have np := s.pos
  have e : precision n k ≤ (n:ℝ)^(-(965/1000:ℝ)*q) := by
    apply rpow_le_rpow_of_exponent_le s.one
    linarith only [s.q_bounds.2, Nat.cast_nonneg (α:=ℝ) k]
  have sum := add_le_add (s.pattern room) e
  rw [← two_mul] at sum
  rw [← mul_pow, mul_comm ((n:ℝ)/f), div_mul_div_cancel₀ np.ne']
  have ee : 0 ≤ precision n k := by unfold precision; positivity
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) s.ratios.1 b) sum
    (by positivity) (by positivity)).trans ?_
  rw [mul_left_comm _ (2:ℝ), ← rpow_mul_natCast np.le, ← rpow_add np]
  have x : (h:ℝ) ≤ b+4*q := by exact_mod_cast high.le
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le s.one
    (by linarith only [x,s.savings.1])) (by norm_num)

theorem absorb :
    30*(2:ℝ)^i * tail n k q ≤ (n:ℝ)^(-2*(q:ℝ)-k/2000) := by
  have two : 2 ≤ (n:ℝ)^(1/100000:ℝ) := (by norm_num : (2:ℝ) ≤ 8).trans s.huge
  have thirty : 30 ≤ ((n:ℝ)^(1/100000:ℝ))^2 :=
    (by norm_num : (30:ℝ) ≤ 8^2).trans (pow_le_pow_left₀ (by norm_num) s.huge _)
  unfold tail
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul thirty (pow_le_pow_left₀ (by norm_num) two i)
      (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [← pow_add, ← rpow_mul_natCast s.pos.le, ← rpow_add s.pos]
  have hk : 100000 ≤ (k:ℝ) := by exact_mod_cast s.big
  apply rpow_le_rpow_of_exponent_le s.one
  push_cast
  linarith only [hk, Nat.cast_le (α:=ℝ) |>.mpr s.i_le]

end Scale

/-! ### Assembly of the signed comparison -/

variable {Ω : Type*} [Fintype Ω]

/-- Tests remaining after prescribing the second block. For a fixed second
word, `a v` is the signed weight times the fourth power of the inner product.
The square estimate only enters when the direct test is too long. -/
structure Row (n k h q : ℕ) (S : Ω → Finset (Fin i)) (a : Ω → ℝ) : Prop where
  direct : ∀ M : Finset (Fin i), M.card+4*q ≤ h →
    |∑ v with M ⊆ S v, a v| ≤ precision n k
  square : ∀ M : Finset (Fin i), h < M.card+4*q → M.card+2*q ≤ h →
    (∑ v with M ⊆ S v, |a v|) ≤ 3 * (2*(i:ℝ)/n)^M.card *
      ((8*(q:ℝ))^(4*q+2) / (n-(k-h)-M.card).descFactorial q + precision n k)
  pins : ∀ M : Finset (Fin i), M.card ≤ h →
    (∑ v with M ⊆ S v, |a v|) ≤ 3 * (2*(i:ℝ)/n)^M.card

variable {S : Ω → Finset (Fin i)} {a : Ω → ℝ}

theorem Row.total (r : Row n k h q S a) : (∑ v, |a v|) ≤ 3 := by
  simpa using r.pins ∅ (by simp)

theorem Row.tail_bound (s : Scale n f i k h q) (r : Row n k h q S a)
    (M : Finset (Fin i)) (high : h < M.card + 4*q) :
    ((n:ℝ)/f)^M.card * (∑ v with M ⊆ S v, |a v|) ≤ 6 * tail n k q := by
  rcases le_or_gt (M.card+2*q) h with mid|last
  · refine (mul_le_mul_of_nonneg_left (r.square M high mid) (by positivity :
      0 ≤ ((n:ℝ)/f)^M.card)).trans ?_
    rw [← mul_assoc, mul_left_comm _ (3:ℝ), mul_assoc (3:ℝ)]
    refine (mul_le_mul_of_nonneg_left (s.square_price high mid) (by norm_num :
      (0:ℝ) ≤ 3)).trans_eq ?_
    ring
  have hm : M.card ≤ i := by simpa using M.card_le_univ
  obtain ⟨T,hT,card⟩ := exists_subset_card_eq (min_le_right h M.card)
  have prob : (∑ v with M ⊆ S v, |a v|) ≤ 3 * (2*(i:ℝ)/n)^(min h M.card) := by
    rw [← card]
    refine le_trans ?_ (r.pins T (by omega))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, hT.trans (mem_filter.mp hv).2⟩
  refine (mul_le_mul_of_nonneg_left prob (by positivity : 0 ≤ ((n:ℝ)/f)^M.card)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (by norm_num) (s.probability_price hm last) (by positivity) (by norm_num)

private lemma exchange (hf : f ≤ n) (hi : 2*i ≤ n) (S : Ω → Finset (Fin i)) (a : Ω → ℝ) :
    (∑ v, a v * kernel n f i (S v).card) =
      ∑ M : Finset (Fin i), coeff n f i M.card * ∑ v with M ⊆ S v, a v := by
  calc
    _ = ∑ v, ∑ M : Finset (Fin i), if M ⊆ S v then coeff n f i M.card * a v else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, expansion hf hi, mul_comm, sum_mul]
      have e : (S v).powerset = univ.filter (fun M => M ⊆ S v) := by ext; simp
      rw [e]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun M _ => by rw [← sum_filter, mul_sum]

private theorem Scale.low_price (s : Scale n f i k h q) :
    precision n k * ((f:ℝ)/n)^i ≤ (((f:ℝ)/n)^i)^2 * tail n k q := by
  have hp := s.pos
  have fp := s.fpos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s.precision_price (sq_nonneg _))
  rw [show (n:ℝ)/f = ((f:ℝ)/n)⁻¹ by rw [inv_div], inv_pow, sq]
  have nz : ((f:ℝ)/n)^i ≠ 0 := by positivity
  exact le_of_eq (by field_simp)

theorem Row.exact_bound (s : Scale n f i k h q) (r : Row n k h q S a) :
    |∑ v, a v * kernel n f i (S v).card| ≤
      (1 + 6*(2:ℝ)^i) * ((((f:ℝ)/n)^i)^2 * tail n k q) := by
  have hi : 2*i ≤ n := by have := s.i_le; have := s.room; omega
  have he : 0 ≤ precision n k := by unfold precision; positivity
  have ht : 0 ≤ tail n k q := by unfold tail; positivity
  rw [exchange s.fit hi]
  calc
    _ ≤ ∑ M : Finset (Fin i), (precision n k * coeff n f i M.card +
        (((f:ℝ)/n)^i)^2 * (6 * tail n k q)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro M _
      have hc := coeff_nonneg n f i M.card
      rw [abs_mul, abs_of_nonneg hc]
      rcases le_or_gt (M.card+4*q) h with low|high
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        rw [mul_comm (precision n k)]
        exact mul_le_mul_of_nonneg_left (r.direct M low) hc
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg he hc))
      refine (mul_le_mul (coeff_scaled s.fit s.fpos hi M) (abs_sum_le_sum_abs _ _)
        (abs_nonneg _) (by positivity)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (r.tail_bound s M high) (sq_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_finset,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      refine (add_le_add_left (b := _) ((mul_le_mul_of_nonneg_left
        (coeff_mass s.fit hi) he).trans s.low_price) _).trans_eq ?_
      ring

private theorem kernel_density (hf : f ≤ n) (hi : 2*i ≤ n) (S : Finset (Fin i)) :
    kernel n f i S.card ≤ ((f:ℝ)/n)^i := by
  rw [expansion hf hi]
  refine le_trans ?_ (coeff_mass hf hi)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => coeff_nonneg _ _ _ _

theorem Row.bound (s : Scale n f i k h q) (r : Row n k h q S a)
    (K : Ω → ℝ) (mix : ∀ v, |K v - kernel n f i (S v).card| ≤
      precision n k * kernel n f i (S v).card) :
    |∑ v, a v * K v| ≤ 10*(2:ℝ)^i * ((((f:ℝ)/n)^i)^2 * tail n k q) := by
  have hi : 2*i ≤ n := by have := s.i_le; have := s.room; omega
  have he : 0 ≤ precision n k := by unfold precision; positivity
  have ht : 0 ≤ tail n k q := by unfold tail; positivity
  let L (v : Ω) := kernel n f i (S v).card
  let B := (((f:ℝ)/n)^i)^2 * tail n k q
  have hB : 0 ≤ B := by unfold B; positivity
  have pert (v : Ω) : |K v - L v| ≤ B :=
    (mix v).trans ((mul_le_mul_of_nonneg_left (kernel_density s.fit hi (S v)) he).trans s.low_price)
  have error : |(∑ v, a v * K v) - ∑ v, a v * L v| ≤ 3*B := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right r.total hB)
    rw [sum_mul]
    refine sum_le_sum fun v _ => ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (pert v) (abs_nonneg _)
  calc
    _ ≤ |(∑ v, a v * K v) - ∑ v, a v * L v| + |∑ v, a v * L v| :=
      by simpa using (abs_add_le ((∑ v, a v * K v) - ∑ v, a v * L v) (∑ v, a v * L v))
    _ ≤ 3*B + (1+6*(2:ℝ)^i)*B := add_le_add error (r.exact_bound s)
    _ ≤ _ := by
      rw [← add_mul]
      have hpow : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
      exact mul_le_mul_of_nonneg_right (by linarith only [hpow]) hB

/-! ### The squared norm of the signed fourth tensor -/

variable {X T : Type*} [Fintype X]

private theorem gram_pair (u v : X → ℝ) :
    (∑ z : X × X, (u z.1 * u z.2) * (v z.1 * v z.2)) = (∑ x, u x * v x)^2 := by
  rw [Fintype.sum_prod_type, sq, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _

def fourth (u : X → ℝ) (z : (X × X) × (X × X)) : ℝ :=
  (u z.1.1 * u z.1.2) * (u z.2.1 * u z.2.2)

theorem gram_four (u v : X → ℝ) :
    (∑ z, fourth u z * fourth v z) = (∑ x, u x * v x)^4 := by
  rw [show 4 = 2*2 by decide, pow_mul, ← gram_pair]
  exact gram_pair (fun p : X × X => u p.1 * u p.2) (fun p : X × X => v p.1 * v p.2)

/-- This has the same definition as `MomentGram.delta` when `X` is a tuple space. -/
def delta (d : Ω → ℝ) (u : Ω → X → ℝ) (z : (X × X) × (X × X)) : ℝ :=
  ∑ v, d v * fourth (u v) z

private theorem delta_sq (d : Ω → ℝ) (u : Ω → X → ℝ) :
    (∑ z, delta d u z ^ 2) = ∑ w, d w * ∑ v, d v * (∑ x, u v x * u w x)^4 := by
  simp only [delta, sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← gram_four, mul_sum, mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-- The entries of the mask kernel can be probabilities with respect to any finite law. -/
def joint (E : Finset T) (p : T → ℝ) (H : T → Ω → ℝ) (v w : Ω) : ℝ :=
  ∑ t ∈ E, p t * (H t v * H t w)

theorem delta_expansion (E : Finset T) (p : T → ℝ) (H : T → Ω → ℝ)
    (d : Ω → ℝ) (u : Ω → X → ℝ) :
    (∑ t ∈ E, p t * ∑ z, delta (fun v => d v * H t v) u z ^ 2) =
      ∑ w, d w * ∑ v, (d v * (∑ x, u v x * u w x)^4) * joint E p H v w := by
  simp only [delta_sq, joint, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  exact sum_congr rfl fun t _ => by ring

/-- Paper lines 802–839, conditional on the direct and square tests and
sampling bounds of the restricted law. This estimate allows the total mass
of the restricted first law to differ from one. -/
theorem markers_restricted (s : Scale n f i k h q)
    (E : Finset T) (p : T → ℝ) (H : T → Ω → ℝ)
    (d : Ω → ℝ) (u : Ω → X → ℝ) (shared : Ω → Ω → Finset (Fin i))
    (mass : (∑ v, |d v|) ≤ 3)
    (mix : ∀ v w, |joint E p H v w - kernel n f i (shared v w).card| ≤
      precision n k * kernel n f i (shared v w).card)
    (rows : ∀ w, Row n k h q (fun v => shared v w)
       (fun v => d v * (∑ x, u v x * u w x)^4)) :
    (∑ t ∈ E, p t * ∑ z, delta (fun v => d v * H t v) u z ^ 2) ≤
      (((f:ℝ)/n)^i)^2 * (n:ℝ)^(-2*(q:ℝ)-k/2000) := by
  have ht : 0 ≤ tail n k q := by unfold tail; positivity
  let B := 10*(2:ℝ)^i * ((((f:ℝ)/n)^i)^2 * tail n k q)
  have hB : 0 ≤ B := by unfold B; positivity
  rw [delta_expansion]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  calc
    _ ≤ (∑ w, |d w|) * B := by
      rw [sum_mul]
      refine sum_le_sum fun w _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((rows w).bound s (fun v => joint E p H v w) (fun v => mix v w)) (abs_nonneg _)
    _ ≤ 3*B := mul_le_mul_of_nonneg_right mass hB
    _ = (((f:ℝ)/n)^i)^2 * (30*(2:ℝ)^i * tail n k q) := by unfold B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left s.absorb (sq_nonneg _)

/-! ### First-block masks on ordered tuples -/

def labels (x : Fin i ↪ Fin n) : Finset (Fin n) := univ.map x

def shared (x y : Fin i ↪ Fin n) : Finset (Fin i) :=
  univ.filter fun a => x a ∈ labels y

theorem union_card (x y : Fin i ↪ Fin n) :
    (labels x ∪ labels y).card = 2*i - (shared x y).card := by
  have eq : (shared x y).map x = labels x ∩ labels y := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
      exact mem_inter.mpr ⟨mem_map.mpr ⟨a,mem_univ _,rfl⟩,(mem_filter.mp ha).2⟩
    · intro hz
      obtain ⟨hx,hy⟩ := mem_inter.mp hz
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  have h := card_union_add_card_inter (labels x) (labels y)
  rw [← eq, card_map, show (labels x).card = i by simp [labels],
    show (labels y).card = i by simp [labels]] at h
  omega

def hit (F A : Finset (Fin n)) (g : Equiv.Perm (Fin n)) : ℝ :=
  if ∀ x ∈ A, g.symm x ∈ F then 1 else 0

def assignment (A : Finset (Fin n)) (y : A ↪ Fin n) (g : Equiv.Perm (Fin n)) : ℝ :=
  if ∀ x : A, g.symm x = y x then 1 else 0

/-- Marginal accuracy on at most twice the length of the predicted block. -/
def Accurate (k i : ℕ) (E : Finset T) (p : T → ℝ) (V : T → Equiv.Perm (Fin n)) : Prop :=
  ∀ (A : Finset (Fin n)), A.card ≤ 2*i → ∀ y : A ↪ Fin n,
    |(∑ t ∈ E, p t * assignment A y (V t)) - (n.descFactorial A.card : ℝ)⁻¹| ≤
      precision n k * (n.descFactorial A.card : ℝ)⁻¹

private theorem hit_sum (F A : Finset (Fin n)) (g : Equiv.Perm (Fin n)) :
    hit F A g = ∑ y : A ↪ F, assignment A (y.trans (Function.Embedding.subtype _)) g := by
  classical
  unfold hit
  split
  next h =>
    let z : A ↪ F := ⟨fun x => ⟨g.symm x,h x x.property⟩,
      fun x y e => Subtype.ext (g.symm.injective (congrArg Subtype.val e))⟩
    rw [sum_eq_single_of_mem z (mem_univ _)]
    · exact (ite_eq_left (show ∀ x : A, g.symm x = (z x : Fin n) from fun _ => rfl)).symm
    intro y _ hy
    refine ite_eq_right fun h' => hy ?_
    exact Function.Embedding.ext fun x => Subtype.ext (h' x).symm
  next h =>
    symm
    refine sum_eq_zero fun y _ => ite_eq_right fun h' => h ?_
    intro x hx
    rw [show g.symm x = (y ⟨x,hx⟩ : Fin n) from h' ⟨x,hx⟩]
    exact (y ⟨x,hx⟩).property

theorem Accurate.contains {E : Finset T} {p : T → ℝ} {V : T → Equiv.Perm (Fin n)}
    (mix : Accurate k i E p V) (F A : Finset (Fin n)) (ha : A.card ≤ 2*i) :
    |(∑ t ∈ E, p t * hit F A (V t)) -
       (F.card.descFactorial A.card : ℝ) / n.descFactorial A.card| ≤
      precision n k * ((F.card.descFactorial A.card : ℝ) / n.descFactorial A.card) := by
  classical
  have card : Fintype.card (A ↪ F) = F.card.descFactorial A.card := by
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe]
  have scale : (F.card.descFactorial A.card : ℝ) / n.descFactorial A.card =
      ∑ _y : A ↪ F, (n.descFactorial A.card : ℝ)⁻¹ := by
    rw [sum_const, card_univ, card, nsmul_eq_mul, div_eq_mul_inv]
  simp_rw [hit_sum, mul_sum]
  rw [sum_comm, scale, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => mix A ha _)

omit [Fintype Ω] in
theorem Accurate.joint_kernel {E : Finset T} {p : T → ℝ} {V : T → Equiv.Perm (Fin n)}
    (mix : Accurate k i E p V) (F : Finset (Fin n)) (x : Ω → Fin i ↪ Fin n) (v w : Ω) :
    |joint E p (fun t a => hit F (labels (x a)) (V t)) v w -
        kernel n F.card i (shared (x v) (x w)).card| ≤
      precision n k * kernel n F.card i (shared (x v) (x w)).card := by
  have e (t : T) :
      hit F (labels (x v)) (V t) * hit F (labels (x w)) (V t) =
      hit F (labels (x v) ∪ labels (x w)) (V t) := by
    unfold hit
    simp only [forall_mem_union]
    split_ifs <;> simp_all
  have h := mix.contains F (labels (x v) ∪ labels (x w)) (by rw [union_card]; omega)
  rw [union_card] at h
  simpa only [joint,e,kernel] using h

abbrev Second (n j : ℕ) := Fin j ↪ Fin n

/-- The signed measure after restricting to a prescribed inverse second
block and multiplying by the number of its possible values. -/
def restrict {j : ℕ} (r : Ω → Second n j) (ρ : Second n j) (d : Ω → ℝ) (v : Ω) : ℝ :=
  if r v = ρ then (n.descFactorial j : ℝ) * d v else 0

omit [Fintype X] in
private theorem undo {j : ℕ} (r : Ω → Second n j) (ρ : Second n j)
    (d : Ω → ℝ) (u : Ω → X → ℝ) (H : Ω → ℝ) (z : (X × X) × (X × X)) :
    delta (fun v => restrict r ρ d v * H v) u z =
      (n.descFactorial j : ℝ) * delta (fun v => if r v = ρ then d v * H v else 0) u z := by
  unfold delta
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : r v = ρ <;> simp [restrict,hv,mul_assoc]

/-- Averaging over the exact second block recovers the square of its sampling
probability. Here `x` and `r` are the inverse images of the two prefixes,
`d` is the difference of the two laws, and the functions `u` are the shifts
of the unit harmonic function. -/
theorem markers {j : ℕ} (F : Finset (Fin n)) (s : Scale n F.card i k h q)
    (hj : h+j = k)
    (E : Finset T) (p : T → ℝ) (V : T → Equiv.Perm (Fin n))
    (x : Ω → Fin i ↪ Fin n) (r : Ω → Second n j) (d : Ω → ℝ) (u : Ω → X → ℝ)
    (mix : Accurate k i E p V)
    (mass : ∀ ρ, (∑ v, |restrict r ρ d v|) ≤ 3)
    (rows : ∀ ρ w, Row n k h q (fun v => shared (x v) (x w))
       (fun v => restrict r ρ d v * (∑ z, u v z * u w z)^4)) :
    ((∑ ρ : Second n j, ∑ t ∈ E, p t * ∑ z,
      delta (fun v => if r v = ρ then d v * hit F (labels (x v)) (V t) else 0) u z ^ 2)
        / (n.descFactorial j : ℝ)) ≤
      (((F.card:ℝ)/n)^i / n.descFactorial j)^2 * (n:ℝ)^(-2*(q:ℝ)-k/2000) := by
  have hn : 0 < (n.descFactorial j : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by have := s.room; omega))
  rw [div_le_iff₀ hn]
  have size : Fintype.card (Second n j) = n.descFactorial j := by
    unfold Second
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  rw [mul_comm, ← size, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun ρ _ => ?_
  rw [card_univ, size, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  have est := markers_restricted s E p (fun t v => hit F (labels (x v)) (V t))
    (restrict r ρ d) u (fun v w => shared (x v) (x w)) (mass ρ) (mix.joint_kernel F x) (rows ρ)
  refine le_trans ?_ est
  apply le_of_eq
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [undo r ρ d u (fun v => hit F (labels (x v)) (V t)), mul_pow]

end Six.MomentMarkers
end
end
