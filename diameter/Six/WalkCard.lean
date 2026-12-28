import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith

/-! ## The size of the tuple lists
Finite bounds for paper.tex lines 1815–1835. The explicit threshold
on log n absorbs both the loss in the falling factorial and 20 log 3. -/

namespace Six.WalkCard
open Finset Real

/-- Injective tuples whose letters lie in S are precisely the embeddings into S. -/
theorem card_tuples_in {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (t : ℕ) :
    #{x : Fin t ↪ α | ∀ i, x i ∈ S} = S.card.descFactorial t := by
  let e : {x : Fin t ↪ α // ∀ i, x i ∈ S} ≃ (Fin t ↪ S) :=
    { toFun := fun x =>
        ⟨fun i => ⟨x.1 i, x.2 i⟩, fun _ _ h => x.1.injective (congrArg Subtype.val h)⟩
      invFun := fun y =>
        ⟨⟨fun i => (y i).1, fun _ _ h => y.injective (Subtype.ext h)⟩, fun i => (y i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_fin]

/-- Logarithms of the full and restricted tuple counts in the entropy bound. -/
theorem card_bounds {n F t : ℕ}
    (hL : 22000 ≤ log (n : ℝ)) (ht : 1 ≤ t) (htF : 2 * t ≤ F) (hFn : F ≤ n)
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F : ℝ)) :
    log (n.descFactorial t : ℝ) ≤ t * log (n : ℝ) ∧
    4999 / 10000 * (t * log (n : ℝ)) ≤ log (F.descFactorial t : ℝ) ∧
    20 * log 3 ≤ 1 / 1000 * (t * log (n : ℝ)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hFp : 0 < (F : ℝ) := by exact_mod_cast (show 0 < F by omega)
  have htp : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  refine ⟨?_, ?_, ?_⟩
  · have hp : 0 < (n.descFactorial t : ℝ) := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (show t ≤ n by omega))
    have hmax : (n.descFactorial t : ℝ) ≤ (n : ℝ) ^ t := by
      exact_mod_cast Nat.descFactorial_le_pow n t
    simpa only [log_pow] using log_le_log hp hmax
  · have hhalf : 0 < (F : ℝ) / 2 := half_pos hFp
    have hmin : (F : ℝ) / 2 ≤ ((F + 1 - t : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (show F ≤ (F + 1 - t) * 2 by omega)
    have hpow : ((F : ℝ) / 2) ^ t ≤ (F.descFactorial t : ℝ) := by
      refine (pow_le_pow_left₀ hhalf.le hmin t).trans ?_
      exact_mod_cast Nat.pow_sub_le_descFactorial F t
    have hlog := log_le_log (pow_pos hhalf t) hpow
    rw [log_pow, log_div hFp.ne' (by norm_num)] at hlog
    have hs := log_le_log (rpow_pos_of_pos hn _) hF
    rw [log_rpow hn] at hs
    have hletter : 4999 / 10000 * log (n : ℝ) ≤ log (F : ℝ) - log 2 := by
      linarith only [hs, hL, Real.log_two_lt_d9]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hletter (Nat.cast_nonneg _)).trans hlog
  · have hA := mul_le_mul_of_nonneg_right htp (show 0 ≤ log (n : ℝ) by linarith)
    linarith only [hA, hL, Real.log_three_lt_d9]

/-- At the tuple levels used here the falling factorial loses at most
a factor of two per letter. -/
theorem two_mul_le_of_level {n F t : ℕ}
    (hL : 22000 ≤ log (n : ℝ))
    (ht : (t : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ))
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F : ℝ)) : 2 * t ≤ F := by
  have hn : 0 < (n : ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg n)
    rw [hz, log_zero] at hL
    norm_num at hL
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpow : 2 * (n : ℝ) ^ (1 / 10 : ℝ) ≤ (n : ℝ) ^ (499999 / 1000000 : ℝ) := by
    rw [← log_le_log_iff (mul_pos h2 (rpow_pos_of_pos hn _)) (rpow_pos_of_pos hn _),
      log_mul h2.ne' (rpow_pos_of_pos hn _).ne', log_rpow hn, log_rpow hn]
    linarith only [hL, Real.log_two_lt_d9]
  exact_mod_cast (mul_le_mul_of_nonneg_left ht h2.le).trans (hpow.trans hF)

/-- The numerical conclusion of the entropy argument, paper.tex lines 1831–1835. -/
theorem list_lower_bound {n F t : ℕ} {D : ℝ}
    (hL : 22000 ≤ log (n : ℝ)) (ht : 1 ≤ t)
    (htn : (t : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ)) (hFn : F ≤ n)
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F : ℝ))
    (hlist : 19 / 2 * (log (F.descFactorial t : ℝ) - D) ≤
      log (n.descFactorial t : ℝ) - log (F.descFactorial t : ℝ) + 20 * log 3) :
    447 / 1000 * (t * log (n : ℝ)) ≤ D := by
  obtain ⟨hn, hf, hl⟩ := card_bounds hL ht (two_mul_le_of_level hL htn hF) hFn hF
  have hA := mul_nonneg (Nat.cast_nonneg t) (show 0 ≤ log (n : ℝ) by linarith)
  linarith only [hA, hlist, hn, hf, hl]

end Six.WalkCard
