import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding in a power block

The recurrence starts at any index `d`, as in paper.tex, lines 2750–2777.
The same estimates apply to the remaining powers after the entropy test at
`2m` (lines 2810–2832). All error terms here are finite.
-/

namespace Six.BlockRound

noncomputable section
open Finset

def G (d M : ℕ) (B : ℝ) : ℝ :=
  ∏ i ∈ Ioc d M, (1 + B / (i : ℝ))

def H (d M : ℕ) : ℝ := ∑ i ∈ Ioc d M, 1 / (i : ℝ)

variable {d k M : ℕ} {B β : ℝ}

theorem G_one_le (d M : ℕ) (hB : 0 ≤ B) : 1 ≤ G d M B :=
  one_le_prod₀ fun i _ => le_add_of_nonneg_right (by positivity)

theorem G_split (hdk : d ≤ k) (hkM : k ≤ M) (B : ℝ) :
    G d M B = G d k B * G k M B :=
  (prod_Ioc_consecutive (fun i => 1 + B / (i : ℝ)) hdk hkM).symm

theorem G_succ (hdM : d ≤ M) (B : ℝ) :
    G d (M + 1) B = G d M B * (1 + B / ((M : ℝ) + 1)) := by
  unfold G
  rw [prod_Ioc_succ_top hdM, Nat.cast_add, Nat.cast_one]

theorem G_mono (hdk : d ≤ k) (hkM : k ≤ M) (hB : 0 ≤ B) :
    G d k B ≤ G d M B := by
  rw [G_split hdk hkM B]
  exact le_mul_of_one_le_right (zero_le_one.trans (G_one_le d k hB)) (G_one_le k M hB)

theorem G_le_exp (d M : ℕ) (hB : 0 ≤ B) : G d M B ≤ Real.exp (B * H d M) := by
  unfold G H
  rw [mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => by positivity) ?_
  intro i _
  rw [← mul_div_assoc, mul_one, add_comm]
  exact Real.add_one_le_exp _

/-- One rounding unit at each step can be charged at the beginning of the block. -/
theorem block_upper_G {t : ℕ → ℝ} (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (ht : ∀ i, d ≤ i → i ≤ M → 0 ≤ t i)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) ≤ (1 + β / ((i : ℝ)+1)) * t i + 1) :
    t M ≤ G d M B * (t d + ((M - d : ℕ) : ℝ)) := by
  induction M, hdM using Nat.le_induction with
  | base => simp [G]
  | succ i hdi ih =>
    have hB := hb.trans hbB
    have hi := ih (fun j hj hj' => ht j hj (hj'.trans (Nat.le_succ i)))
      (fun j hj hj' => hstep j hj (Nat.lt_succ_of_lt hj'))
    have hfactor : 1 + β / ((i : ℝ)+1) ≤ 1 + B / ((i : ℝ)+1) :=
      add_le_add_right (div_le_div_of_nonneg_right hbB (by positivity)) _
    have hnext := G_one_le d (i+1) hB
    have he : ((i + 1 - d : ℕ) : ℝ) = ((i - d : ℕ) : ℝ) + 1 := by
      rw [Nat.succ_sub hdi, Nat.cast_succ]
    calc
      t (i+1) ≤ (1 + β / ((i : ℝ)+1)) * t i + 1 := hstep i hdi (Nat.lt_succ_self i)
      _ ≤ (1 + B / ((i : ℝ)+1)) * (G d i B * (t d + ((i - d : ℕ) : ℝ))) +
            G d (i+1) B :=
        add_le_add (mul_le_mul hfactor hi (ht i hdi (Nat.le_succ i)) (by positivity)) hnext
      _ = G d (i+1) B * (t d + ((i + 1 - d : ℕ) : ℝ)) := by
        rw [he, G_succ hdi]
        ring

theorem block_upper {t : ℕ → ℝ} (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (ht : ∀ i, d ≤ i → i ≤ M → 0 ≤ t i)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) ≤ (1 + β / ((i : ℝ)+1)) * t i + 1) :
    t M ≤ Real.exp (B * H d M) * (t d + ((M - d : ℕ) : ℝ)) :=
  (block_upper_G hdM hb hbB ht hstep).trans
    (mul_le_mul_of_nonneg_right (G_le_exp d M (hb.trans hbB))
      (add_nonneg (ht d le_rfl hdM) (by positivity)))

variable {t : ℕ → ℕ}

/-- The exact ceiling recursion, with the cap `B` allowed above the actual rate `β`. -/
theorem block_upper_G_ceil (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    (t M : ℝ) ≤ G d M B * ((t d : ℝ) + ((M - d : ℕ) : ℝ)) := by
  apply block_upper_G (t := fun i => (t i : ℝ)) hdM hb hbB (fun _ _ _ => by positivity)
  intro i hi hi'
  rw [hstep i hi hi']
  exact (Nat.ceil_lt_add_one (by positivity)).le

theorem block_upper_ceil (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    (t M : ℝ) ≤ Real.exp (B * H d M) * ((t d : ℝ) + ((M - d : ℕ) : ℝ)) :=
  (block_upper_G_ceil hdM hb hbB hstep).trans
    (mul_le_mul_of_nonneg_right (G_le_exp d M (hb.trans hbB)) (by positivity))

theorem block_mono_ceil (hdM : d ≤ M) (hb : 0 ≤ β)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    t d ≤ t M := by
  induction M, hdM using Nat.le_induction with
  | base => exact le_rfl
  | succ i hdi ih =>
    apply (ih (fun j hj hj' => hstep j hj (Nat.lt_succ_of_lt hj'))).trans
    rw [hstep i hdi (Nat.lt_succ_self i)]
    have h : (t i : ℝ) ≤ (⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊ : ℝ) :=
      (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_right (by positivity))).trans (Nat.le_ceil _)
    exact_mod_cast h

/-- For an interval endpoint crossed by this block, division by `log n` gives
a uniform finite bound on the overshoot (paper.tex, lines 3261–3268). -/
theorem block_overshoot_ceil (hdM : d ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (ht : 0 < t d)
    (hstep : ∀ i, d ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    Real.log (t M) - Real.log (t d) ≤ B * H d M + (M : ℝ) := by
  have ht1 : 1 ≤ (t d : ℝ) := by exact_mod_cast ht
  have htd : 0 < (t d : ℝ) := by exact_mod_cast ht
  have htM : 0 < (t M : ℝ) := by exact_mod_cast ht.trans_le (block_mono_ceil hdM hb hstep)
  rw [sub_le_iff_le_add, Real.log_le_iff_le_exp htM, Real.exp_add, Real.exp_log htd,
    Real.exp_add, mul_assoc]
  apply (block_upper_ceil hdM hb hbB hstep).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  calc
    (t d : ℝ) + ((M - d : ℕ) : ℝ) ≤ (t d : ℝ) + (M : ℝ) :=
      add_le_add_right (Nat.cast_le.mpr (Nat.sub_le M d)) _
    _ ≤ ((M : ℝ) + 1) * (t d : ℝ) := by
      rw [add_mul, one_mul, add_comm]
      exact add_le_add_left (le_mul_of_one_le_right (by positivity) ht1) _
    _ ≤ Real.exp M * (t d : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) htd.le

/-- Uncompleted part of a block, with the rounding loss explicit. The proof
only uses the steps from `k` onwards. Take `k = 2*m` at the entropy test. -/
theorem block_ratio_ceil (hdk : d ≤ k) (hkM : k ≤ M) (hb : 0 ≤ β) (hbB : β ≤ B)
    (ht : 0 < t M)
    (hstep : ∀ i, k ≤ i → i < M → t (i+1) = ⌈(1 + β / ((i : ℝ)+1)) * (t i : ℝ)⌉₊) :
    G d k B / G d M B - ((M - k : ℕ) : ℝ) / (t M : ℝ) ≤ (t k : ℝ) / (t M : ℝ) := by
  have hGt := zero_lt_one.trans_le (G_one_le d M (hb.trans hbB))
  have htM : 0 < (t M : ℝ) := by exact_mod_cast ht
  rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hGt htM, G_split hdk hkM B]
  apply (mul_le_mul_of_nonneg_left (block_upper_G_ceil hkM hb hbB hstep)
    (zero_le_one.trans (G_one_le d k (hb.trans hbB)))).trans
  exact le_of_eq (by ring)

end
end Six.BlockRound
