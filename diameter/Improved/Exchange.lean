import Improved.Diagram

/-!
# Sampling without replacement using three or four queries

Averaging a fresh query over unused arguments gives two-sided estimates.
We allow sampling laws conditioned on an initial list of fixed letters.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {budget : ℕ}
variable {B : Finset (A n)} {μ : Babai.Law B}

open Equiv

def fine (n : ℕ) := (log (n:ℝ)^2)⁻¹

lemma finer (hn : Tall n) : fine n ≤ δ n :=
  (inv_anti₀ hn.plus (le_self_pow₀ (by linarith only [hn.L]) (by decide : (2:ℕ) ≠ 0))).trans
    (inverse_le hn)

/-- The budget is clamped to three or four. Only the final comparison of two
random rows requires four. A fixed row uses just three. -/
structure Sample (μ : Babai.Law B) (η : ℝ := δ n) (budget : ℕ := 4) : Prop where
  tall : Tall n
  large : fine n ≤ η
  small : η ≤ δ n
  exchange : ∀ {T : Finset (Fin n)} {x y : Fin n}, T.card < max 3 (min 4 budget) → x ∉ T → y ∉ T →
    ∀ {D : Sym n → Fin n → ℝ}, Pair.Reads T D → (∀ σ i, 0 ≤ D σ i) →
    μ.mean (fun w => D w.val (w.val x)) ≤ (1+η)*μ.mean (fun w => D w.val (w.val y))

variable {η : ℝ}

lemma Sample.bounds (h : Sample μ η budget) : 0 < η ∧ η ≤ 1/10^100 :=
  ⟨lt_of_lt_of_le (by have := h.tall.plus;unfold fine;positivity) h.large,
    h.small.trans (tiny h.tall).2⟩

lemma Sample.coarse (h : Sample μ η budget) : Sample μ (δ n) budget := by
  refine ⟨h.tall,finer h.tall,le_rfl,?_⟩
  intro T x y ht hx hy D q p
  exact (h.exchange ht hx hy q p).trans (mul_le_mul_of_nonneg_right
    (add_le_add_right h.small _) (μ.lower _ _ fun _ _ => p _ _))

lemma spare_delta (hn : Tall n) : 100 ≤ fine n * n := by
  rw [fine,←div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hn.plus)]
  apply le_trans _ (hn.toRoom.spare.trans
    (Real.rpow_le_self_of_one_le hn.one.le (by norm_num)))
  have a := pow_le_pow_right₀ (by linarith only [hn.L] : 1 ≤ log (n:ℝ)) (by decide : 1 ≤ 8)
  rw [pow_one] at a
  rw [show (10:ℕ)=8+2 by rfl,pow_add]
  exact mul_le_mul_of_nonneg_right (by linarith only [a,hn.L]) (sq_nonneg _)

lemma Sample.many_unused (h : Sample μ η budget) (ht : T.card < max 3 (min 4 budget)) :
    (1+η)*n ≤ (1+3*η)*(Tᶜ).card := by
  have e : (T.card:ℝ) + (Tᶜ).card = n := by
    exact_mod_cast (by rw [card_add_card_compl,Fintype.card_fin] : T.card+(Tᶜ).card=n)
  have f : (T.card:ℝ) ≤ 4 := by exact_mod_cast (show T.card ≤ 4 by omega)
  have z := (spare_delta h.tall).trans (mul_le_mul_of_nonneg_right h.large (Nat.cast_nonneg _))
  linarith only [z,e,f,mul_le_mul_of_nonneg_left f h.bounds.1.le,
    congrArg (fun a : ℝ => a * η) e,h.bounds.2]

end Diameter250.Initial
