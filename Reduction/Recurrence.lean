import Reduction.Input

/-!
# A scale recurrence sufficing for the square

The sole extra hypothesis is a one-step bound at a smaller radius,
possibly for another marking of the same group. The analytic proof
of that bound in the accompanying note is not formalised in this file.
-/

open Real Vtlean.NonVN Vtlean.FiniteSimple
open scoped Pointwise
noncomputable section

namespace Babai
open Alt

namespace Geodesic
variable {G : Type*} [Group G] {S : Finset G} {R : ℝ}

/-- If a generator and its inverse never enlarge a ball at one step, every
word stays in that ball. This avoids choosing shortest words. -/
private theorem full_of_stable (hS : Subgroup.closure (S : Set G) = ⊤) (n : ℕ)
    (h : ball S (n + 1 : ℕ) ⊆ ball S n) : ∀ z, z ∈ ball S n := by
  classical
  have step (a b : G) (ha : a ∈ ball S n) (hb : b ∈ alphabet S) :
      a * b ∈ ball S n := by
    apply h
    simp only [ball, Nat.floor_natCast] at ha ⊢
    rw [pow_succ]
    exact Finset.mul_mem_mul ha hb
  intro z
  have hz : z ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  exact Subgroup.closure_induction_right (p := fun a _ => a ∈ ball S n)
    (one_ball S _)
    (fun x _ y hy hx => step x y hx (letters hy))
    (fun x _ y hy hx => step x _ hx (inv_alphabet.mpr (letters hy))) hz

theorem trivial_growth (hS : Subgroup.closure (S : Set G) = ⊤)
    (hne : ¬ ∀ x, x ∈ ball S R) (hR : 0 ≤ R) :
    ⌊R⌋₊ + 1 ≤ (ball S R).card := by
  classical
  suffices aux : ∀ n : ℕ, (n : ℝ) ≤ R → n + 1 ≤ (ball S n).card by
    exact (aux ⌊R⌋₊ (Nat.floor_le hR)).trans (Finset.card_le_card (ball_mono (Nat.floor_le hR)))
  intro n
  induction n with
  | zero =>
    intro _
    exact Finset.card_pos.mpr ⟨1, one_ball _ _⟩
  | succ n ih =>
    intro hn
    have hr : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hstrict : ball S n ⊂ ball S (n + 1 : ℕ) :=
      ⟨ball_mono hr, fun h => hne fun z =>
        ball_mono (hr.trans hn) (full_of_stable hS n h z)⟩
    exact Nat.succ_le_of_lt ((ih (hr.trans hn)).trans_lt (Finset.card_lt_card hstrict))

theorem radius_lt_card (hS : Subgroup.closure (S : Set G) = ⊤)
    (hne : ¬ ∀ x, x ∈ ball S R) (hR : 0 ≤ R) :
    R < (ball S R).card := by
  have h : ((⌊R⌋₊ + 1 : ℕ) : ℝ) ≤ (ball S R).card := by
    exact_mod_cast trivial_growth hS hne hR
  push_cast at h
  exact (Nat.lt_floor_add_one R).trans_le h

end Geodesic

/-- A descent in log radius. It is required only on small, proper balls. -/
def ScaleStep (a K T : ℝ) (n : ℕ) : Prop :=
  ∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
  ∀ R : ℝ, 1 ≤ R → R < diam S → T ≤ log R → volume S R ≤ (log R)^2 →
    ∃ Y : Finset (A n), Subgroup.closure (Y : Set (A n)) = ⊤ ∧
    ∃ r : ℝ, 1 ≤ r ∧ r < diam Y ∧ log r = log R / a ∧
       volume Y r ≤ K * (volume S R / log R)^2

/-- From a geodesic lower bound to a square, with one uniform constant. -/
theorem growth_of_step {a K T : ℝ} (ha : 2 ≤ a) (hk : 0 < K) (ht : 2 ≤ T)
    {n : ℕ} (step : ScaleStep a K T n) (S : Finset (A n))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    GrowthAt S (T+K*a^2)⁻¹ 2 := by
  let c := (T+K*a^2)⁻¹
  have ap : 0 < a := by linarith
  have tp : 0 < T := by linarith
  have one : 1 ≤ T+K*a^2 := by linarith [show 0 < K*a^2 by positivity]
  have cp : 0 < c := by unfold c;positivity
  have c1 : c ≤ 1 := inv_le_one_of_one_le₀ one
  have ct : c*T ≤ 1 := (inv_mul_le_iff₀ (by positivity : 0 < T+K*a^2)).mpr
    (by linarith [show 0 < K*a^2 by positivity])
  have ck : c*(K*a^2) ≤ 1 := (inv_mul_le_iff₀ (by positivity : 0 < T+K*a^2)).mpr
    (by linarith)
  have aux : ∀ m : ℕ, ∀ Y : Finset (A n), Subgroup.closure (Y : Set (A n)) = ⊤ →
      ∀ R : ℝ, 1 ≤ R → R < diam Y → log R ≤ (m:ℝ) → c*(log R)^2 ≤ volume Y R := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro Y g R hr hd hl
      have lr := log_nonneg hr
      have geo : log R ≤ volume Y R := by
        rcases subsingleton_or_nontrivial (A n) with hs|_
        · rw [diam,SimpleGraph.diam_eq_zero.mpr (.inr hs),Nat.cast_zero] at hd
          linarith
        have z := (diam_le_iff g (by linarith : 0 ≤ R)).not.mp hd.not_ge
        exact log_le_log (by linarith) (Geodesic.radius_lt_card g z (by linarith)).le
      rcases le_or_gt (log R) T with small|large
      · have cb := (mul_le_mul_of_nonneg_left small cp.le).trans ct
        rw [sq,←mul_assoc]
        exact (mul_le_of_le_one_left lr cb).trans geo
      by_contra! bad
      have lp := tp.trans large
      have upper := bad.le.trans (mul_le_of_le_one_left (sq_nonneg _) c1)
      obtain ⟨Z,gz,r,rr,rd,eq,lo⟩ := step Y g R hr hd large.le upper
      have hm : 0 < m := Nat.cast_pos.mp (lp.trans_le hl)
      have small : log r ≤ ((m-1:ℕ):ℝ) := by
        rw [eq,Nat.cast_sub hm,Nat.cast_one]
        apply (div_le_iff₀ ap).mpr
        nlinarith
      have lower := ih (m-1) (by omega) Z gz r rr rd small
      have v : volume Y R / log R < c * log R := by
        apply (div_lt_iff₀ lp).mpr
        rwa [mul_assoc, ← sq]
      have strict := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ v (div_nonneg (volume_nonneg _ _) lp.le)
          (by decide : (2 : ℕ) ≠ 0)) hk
      apply (lower.trans lo).not_gt
      apply lt_of_lt_of_le strict
      rw [eq,div_pow,← mul_div_assoc]
      apply (le_div_iff₀ (sq_pos_of_pos ap)).mpr
      calc
        _ = (c*(K*a^2)) * (c * log R ^ 2) := by ring
        _ ≤ c * log R ^ 2 := mul_le_of_le_one_left (by positivity) ck
  intro R hr hd
  rw [Real.rpow_two]
  exact aux ⌈log R⌉₊ S gen R hr hd (Nat.le_ceil _)

/-- The scale recurrence alone would close the polynomial theorem. -/
theorem alternating_from_step {a K T : ℝ} (ha : 2 ≤ a) (hk : 0 < K) (ht : 2 ≤ T) :
    ∃ C : ℕ, ∀ n ≥ 3, ScaleStep a K T n → ∀ S : Finset (A n),
    Subgroup.closure (S : Set (A n)) = ⊤ →
    (SimpleGraph.mulCayley (S : Set (A n))).diam ≤ n^C := by
  have tp : 0 < T := by linarith
  obtain ⟨C,h⟩ := alternating_from_square (T+K*a^2)⁻¹ (by positivity)
  exact ⟨C,fun n hn step S gen => h n hn S gen (growth_of_step ha hk ht step S gen)⟩

end Babai
