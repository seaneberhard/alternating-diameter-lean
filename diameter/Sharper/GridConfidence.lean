import OpenCore

/-!
# Simultaneous confidence for repeated grids in Section 5

Use the one-grid variance bound and Chebyshev to supply `single`.
Independence is used between the K complete grids for a fixed pair.
The union bound is over pairs, so the permutation tested on the good
event may itself be chosen after observing the grids.
-/
noncomputable section
open Finset
namespace Diameter250.Faster.Independent.GridConfidence
open Diameter250.Faster.Independent.Core

/-- If a nonnegative average violates the doubled lower estimate,
the ordinary estimate fails on at least half the sample mass. -/
theorem half_bad {Ω : Type*} (ν : Law Ω) {Y : Ω → ℝ} {r u : ℝ}
    (hY : ∀ ω, 0 ≤ Y ω) (h : r > 2 * ν.ex Y + u) :
    (1:ℝ)/2 ≤ ν.pr (fun ω => r > Y ω + u) := by
  have pos : 0 < r-u := by linarith only [h,ν.ex_nonneg Y hY]
  have lower : r-u ≤ ν.ex (fun ω => Y ω + (if r > Y ω + u then r-u else 0)) := by
    apply ν.const_le_ex
    intro ω
    split
    · exact le_add_of_nonneg_left (hY ω)
    · linarith
  rw [ν.ex_add,ν.ex_ite (fun ω => r > Y ω + u) (r-u) 0,mul_zero,add_zero] at lower
  apply (mul_le_mul_iff_left₀ pos).mp
  linarith only [lower,h]

/-- A product moment bound for the probability of at least K/2 failures.
The integer inequality K ≤ 2m avoids rounding when K is odd. -/
theorem half_tail {Ω : Type*} [Finite Ω] [Nonempty Ω] {K : ℕ} [NeZero K]
    (E : Ω → Prop) {c : ℝ} (hc : 1 ≤ c) :
    (unif (Fin K → Ω)).pr
      (fun z => (1:ℝ)/2 ≤ (unif (Fin K)).pr (fun k => E (z k))) ≤
      (((unif Ω).pr E * c^2 + (1-(unif Ω).pr E))/c)^K := by
  classical
  let φ (ω : Ω) : ℝ := if E ω then c^2 else 1
  let Z (z : Fin K → Ω) : ℝ := ∏ k, φ (z k)
  have cp : 0 < c := zero_lt_one.trans_le hc
  have nn (z : Fin K → Ω) : 0 ≤ Z z :=
    prod_nonneg fun _ _ => by unfold φ; split <;> positivity
  have large (z : Fin K → Ω)
      (h : (1:ℝ)/2 ≤ (unif (Fin K)).pr (fun k => E (z k))) : c^K ≤ Z z := by
    rw [pr_unif,Fintype.card_fin] at h
    have kp : 0 < (K:ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
    have count : K ≤ 2 * (univ.filter (fun k => E (z k))).card := by
      exact_mod_cast (show (K:ℝ) ≤ 2 * ((univ.filter (fun k => E (z k))).card:ℝ) by
        linarith only [(le_div_iff₀ kp).mp h])
    unfold Z φ
    rw [← prod_filter,prod_const,← pow_mul]
    exact pow_le_pow_right₀ hc count
  have moment : (unif (Fin K → Ω)).ex Z =
      ((unif Ω).pr E * c^2 + (1-(unif Ω).pr E))^K := by
    unfold Z
    rw [ex_unif_prod (Ω:=fun _ : Fin K => Ω) (fun _ => φ),prod_const,card_univ,
      Fintype.card_fin]
    unfold φ
    rw [Law.ex_ite,mul_one]
  apply ((unif (Fin K → Ω)).pr_mono large).trans
  apply ((unif (Fin K → Ω)).pr_ge_le nn (pow_pos cp K)).trans
  rw [moment,div_pow]

/-- Choose c = 4. Each failure contributes 16, and the product
expectation is bounded by (31/16)^K. -/
theorem repeated {Ω : Type*} [Finite Ω] [Nonempty Ω] {K : ℕ} [NeZero K]
    {Y : Ω → ℝ} {r u : ℝ} (hY : ∀ ω, 0 ≤ Y ω)
    (single : (unif Ω).pr (fun ω => r > Y ω + u) ≤ 1/16) :
    (unif (Fin K → Ω)).pr
      (fun z => r > 2 * (unif (Fin K)).ex (fun k => Y (z k)) + u) ≤ (31/64:ℝ)^K := by
  let E (ω : Ω) := r > Y ω + u
  apply le_trans _ ((half_tail (K:=K) E (by norm_num : (1:ℝ) ≤ 4)).trans
    (pow_le_pow_left₀ ?_ ?_ K))
  · exact Law.pr_mono _ fun z h =>
      half_bad (unif (Fin K)) (Y:=fun k => Y (z k)) (fun k => hY _) h
  · linarith only [(unif Ω).pr_nonneg E]
  · change (unif Ω).pr E ≤ 1/16 at single
    linarith only [single]

variable {P : Type} [Fintype P] {n l K : ℕ} [NeZero n] [NeZero l] [NeZero K]
  {X : Arr P n} {η : ℝ}

theorem confidence_sharp
    (single : ∀ a b : Fin n, (unif (Grid P n l)).pr
      (fun z => edge X a b > avg (dif X a b) z + η/(n:ℝ)) ≤ 1/16) :
    (unif (Fin K → Grid P n l)).pr (fun z => ¬good X η z) ≤ (n:ℝ)^2 * (31/64:ℝ)^K := by
  let fail (p : Fin n × Fin n) (z : Fin K → Grid P n l) :=
    edge X p.1 p.2 > 2 * many (dif X p.1 p.2) z + η/(n:ℝ)
  have each (p : Fin n × Fin n) :
      (unif (Fin K → Grid P n l)).pr (fail p) ≤ (31/64:ℝ)^K := by
    have nn (z : Grid P n l) : 0 ≤ avg (dif X p.1 p.2) z :=
      Law.ex_nonneg _ _ fun _ => sq_nonneg _
    exact repeated (K:=K) nn (single p.1 p.2)
  have cover (z : Fin K → Grid P n l) (h : ¬good X η z) : ∃ p, fail p z := by
    unfold good at h
    push Not at h
    obtain ⟨a,b,e⟩ := h
    exact ⟨(a,b),e⟩
  apply ((unif (Fin K → Grid P n l)).pr_mono cover).trans
  apply ((unif (Fin K → Grid P n l)).pr_exists_le_card_mul_const (E:=fail) each).trans
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq]

/-- The n² 2⁻ᴷ estimate used with η equal to half the score threshold. -/
theorem confidence (_hη : 0 < η)
    (single : ∀ a b : Fin n, (unif (Grid P n l)).pr
      (fun z => edge X a b > avg (dif X a b) z + η/(n:ℝ)) ≤ 1/16) :
    (unif (Fin K → Grid P n l)).pr (fun z => ¬good X η z) ≤ (n:ℝ)^2 * (1/2:ℝ)^K :=
  (confidence_sharp (K:=K) single).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) K) (sq_nonneg _))

end Diameter250.Faster.Independent.GridConfidence
end
