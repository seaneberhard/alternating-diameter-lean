import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.GroupAction.Embedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
The reciprocal orbit sum in paper.tex, lines 376–382 and 630.
We use the fibre count from Faster/CollisionMass and Sharper/SpeedMass,
keeping the diagonal contribution separate and allowing an arbitrary
reachable set containing the images of the selected words.
-/

open Finset

namespace Six.OrbitPairs

section Collision

variable {G X : Type*} [DecidableEq X]

/-- Cauchy–Schwarz applied to the multiplicities of the possible endpoints. -/
private lemma inverse_card_mul_sq {B : Finset G} (hB : B.Nonempty)
    (R : Finset X) (f : G → X) (maps : ∀ a ∈ B, f a ∈ R) :
    (R.card : ℝ)⁻¹ * (B.card : ℝ)^2 ≤
      ∑ a ∈ B, ∑ b ∈ B, if f a = f b then (1 : ℝ) else 0 := by
  let m : X → ℝ := fun y => ((B.filter fun a => f a = y).card : ℝ)
  have total : ∑ y ∈ R, m y = (B.card:ℝ) := by
    simpa only [m, sum_const, nsmul_eq_mul, mul_one] using
      sum_fiberwise_of_maps_to maps (fun _ => (1:ℝ))
  have pairs : (∑ y ∈ R, m y ^ 2) =
      ∑ a ∈ B, ∑ b ∈ B, if f a = f b then (1:ℝ) else 0 := by
    calc
      _ = ∑ a ∈ B, m (f a) := by
        simpa only [m, sum_const, nsmul_eq_mul, sq] using sum_fiberwise_of_maps_to' maps m
      _ = _ := by
        refine sum_congr rfl fun a _ => ?_
        have e : (B.filter fun b => f b = f a) = (B.filter fun b => f a = f b) := by
          ext b
          rw [mem_filter, mem_filter]
          exact and_congr_right fun _ => eq_comm
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact congrArg (fun T : Finset G => (T.card:ℝ)) e
  have cs := sum_mul_sq_le_sq_mul_sq R m (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, total, pairs] at cs
  obtain ⟨a, ha⟩ := hB
  have pos : 0 < (R.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨f a, maps a ha⟩)
  rwa [mul_comm, ← div_eq_mul_inv, div_le_iff₀ pos]

/-- Summing over starts exchanges the two draws with the count of agreements.
The diagonal contributes the size of the space divided by the sample size. -/
theorem reciprocal_bound [Fintype X] {B : Finset G} (hB : B.Nonempty)
    (R : X → Finset X) (f : G → X → X) (maps : ∀ x, ∀ a ∈ B, f a x ∈ R x)
    {H : ℝ} (hH : 0 ≤ H)
    (off : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      ((univ.filter fun x => f a x = f b x).card : ℝ) ≤ H) :
    (∑ x, ((R x).card : ℝ)⁻¹) ≤ (Fintype.card X : ℝ) / B.card + H := by
  classical
  have hp : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hB)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  calc
    _ ≤ ∑ x, ∑ a ∈ B, ∑ b ∈ B, if f a x = f b x then (1:ℝ) else 0 := by
      rw [sum_mul]
      exact sum_le_sum fun x _ => inverse_card_mul_sq hB (R x) (fun a => f a x) (maps x)
    _ = ∑ a ∈ B, ∑ b ∈ B, ((univ.filter fun x => f a x = f b x).card : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ B, ∑ b ∈ B, (H + if a = b then (Fintype.card X : ℝ) else 0) := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      by_cases e : a = b
      · subst b
        simpa using
          (le_add_of_nonneg_left hH : (Fintype.card X : ℝ) ≤ H + Fintype.card X)
      rw [ite_eq_right e, add_zero]
      exact off a ha b hb e
    _ = ∑ _a ∈ B, ((B.card : ℝ)*H + Fintype.card X) := by
      refine sum_congr rfl fun a ha => ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, ite_eq_left ha]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
      ring

end Collision

variable {G : Type*} [Group G] {n : ℕ} [MulAction G (Fin n)]

/-- A collision on an ordered pair gives two fixed points of the quotient. -/
theorem pair_agreements_le {a b : G} {F : ℝ}
    (h : ((univ.filter fun i : Fin n => (a⁻¹ * b) • i = i).card : ℝ) ≤ F) :
    ((univ.filter fun x : Fin 2 ↪ Fin n => a • x = b • x).card : ℝ) ≤ F^2 := by
  let D := univ.filter fun i : Fin n => (a⁻¹ * b) • i = i
  have count : (univ.filter fun x : Fin 2 ↪ Fin n => a • x = b • x).card ≤
      (D ×ˢ D).card := by
    refine card_le_card_of_injOn (fun x : Fin 2 ↪ Fin n => (x 0, x 1)) ?_ ?_
    · intro x hx
      have e := (mem_filter.mp hx).2
      have fixed (i : Fin 2) : x i ∈ D := by
        have eq : a • (x i) = b • (x i) := congrArg (fun y : Fin 2 ↪ Fin n => y i) e
        exact mem_filter.mpr ⟨mem_univ _, by rw [mul_smul, ← eq, inv_smul_smul]⟩
      exact mem_product.mpr ⟨fixed 0, fixed 1⟩
    intro x _ y _ e
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  apply (Nat.cast_le.mpr count).trans
  rw [card_product, Nat.cast_mul, ← sq]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 2

/-- For ordered distinct pairs, a bound on the fixed letters of each
off-diagonal quotient gives the claimed reciprocal orbit sum. -/
theorem reciprocal_pair_bound {B : Finset G} (hB : B.Nonempty)
    (R : (Fin 2 ↪ Fin n) → Finset (Fin 2 ↪ Fin n))
    (maps : ∀ x, ∀ a ∈ B, a • x ∈ R x) {F : ℝ}
    (sep : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      ((univ.filter fun i : Fin n => (a⁻¹ * b) • i = i).card : ℝ) ≤ F) :
    (∑ x, ((R x).card : ℝ)⁻¹) ≤ (n.descFactorial 2 : ℝ) / B.card + F^2 := by
  have h := reciprocal_bound hB R (fun a x => a • x) maps (sq_nonneg F)
    (fun a ha b hb ne => pair_agreements_le (sep a ha b hb ne))
  simpa only [Fintype.card_embedding_eq, Fintype.card_fin] using h

open Real

/-- With at least n words, the diagonal term is at most n. This form also
covers the second opening in paper.tex, lines 3217–3224, with ρ = 0.5054. -/
theorem power_pair_bound {B : Finset G} (hn : 0 < n) (hB : n ≤ B.card)
    (R : (Fin 2 ↪ Fin n) → Finset (Fin 2 ↪ Fin n))
    (maps : ∀ x, ∀ a ∈ B, a • x ∈ R x) {ρ : ℝ}
    (sep : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      ((univ.filter fun i : Fin n => (a⁻¹ * b) • i = i).card : ℝ) ≤ (n:ℝ)^ρ) :
    (∑ x, ((R x).card : ℝ)⁻¹) ≤ (n:ℝ) + (n:ℝ)^(2*ρ) := by
  have hp := hn.trans_le hB
  apply (reciprocal_pair_bound (card_pos.mp hp) R maps sep).trans
  rw [two_mul, Real.rpow_add (Nat.cast_pos.mpr hn), ← sq]
  gcongr
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp)]
  calc
    _ ≤ (n:ℝ)^2 := by exact_mod_cast Nat.descFactorial_le_pow n 2
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB) (Nat.cast_nonneg _)

/-- The number of doublings used in the local mass argument. -/
theorem pair_space_count {L : ℕ} (hn : 0 < n) (low : 4*log (n:ℝ) ≤ L) :
    (Fintype.card (Fin 2 ↪ Fin n) : ℝ) ≤ 2^L := by
  have cap : (Fintype.card (Fin 2 ↪ Fin n) : ℝ) ≤ (n:ℝ)^2 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.descFactorial_le_pow n 2
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  apply cap.trans
  rw [← log_le_log_iff (pow_pos hp _) (by positivity), log_pow, log_pow]
  push_cast
  have half : 1/2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  linarith only [low, mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) L)]

private lemma absorb_logs {x : ℝ} {L : ℕ} (hx : 0 < x) (large : 10^12 ≤ log x)
    (lim : (L:ℝ) < 4 * log x + 1) :
    6 * (4 * (L:ℝ) + 4) ≤ x^(1/10000:ℝ) := by
  have pos : 0 ≤ log x := by linarith only [large]
  have small : log x / 20000 ≤ exp (log x / 20000) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ ≤ (log x / 20000)^2 := by
      linarith only [large, lim, mul_le_mul_of_nonneg_right large pos]
    _ ≤ exp (log x / 20000)^2 := pow_le_pow_left₀ (by positivity) small 2
    _ = _ := by
      rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hx]
      congr 1
      push_cast
      ring

/-- Applied to the radius supplied by Faster.packing. In the three instances
at lines 382, 630 and 3222 the exponents (α, ρ, β) can be taken to be
(0.0021, 0.6674, 1.337), (0.001, 0.677, 1.35525), (0.001, 0.5054, 1.01205). -/
theorem packing_radius {L : ℕ} {W α ρ β : ℝ}
    (hn : 0 < n) (large : 10^12 ≤ log (n:ℝ)) (lim : (L:ℝ) < 4 * log (n:ℝ) + 1)
    (half : 1 ≤ 2*ρ) (slack : α + 2*ρ + 1/10000 ≤ β)
    (mass : W ≤ (n:ℝ) + (n:ℝ)^(2*ρ)) :
    (4*(L:ℝ)+4)*(n:ℝ)^α*(2*W+2) ≤ (n:ℝ)^β := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have dom : (n:ℝ) ≤ (n:ℝ)^(2*ρ) := by
    simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le one half)
  have cap : 2*W+2 ≤ 6*(n:ℝ)^(2*ρ) := by linarith only [one, dom, mass]
  calc
    _ ≤ (4*(L:ℝ)+4)*(n:ℝ)^α*(6*(n:ℝ)^(2*ρ)) :=
      mul_le_mul_of_nonneg_left cap (by positivity)
    _ = (n:ℝ)^(α+2*ρ) * (6*(4*(L:ℝ)+4)) := by rw [Real.rpow_add hp]; ring
    _ ≤ (n:ℝ)^(α+2*ρ) * (n:ℝ)^(1/10000:ℝ) :=
      mul_le_mul_of_nonneg_left (absorb_logs hp large lim) (by positivity)
    _ ≤ _ := by rw [← Real.rpow_add hp]; exact rpow_le_rpow_of_exponent_le one slack

end Six.OrbitPairs
