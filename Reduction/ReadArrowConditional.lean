import Reduction.ReadArrowGram
import Reduction.ReadArrowPair
import Reduction.FourthCount

/-! The conditional trace bound of Lemma 10.3. Keep the prescribed
prefix as an indicator throughout and average the diagonal separately. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow

variable {n k p q : ℕ} {C S J : Finset (A n)} {ν : Law C}
  {u : Tuples n q → ℝ} {r : ℝ}

/-- The support condition is needed only for a pair of distinct words.
Their quotient costs 2r in the original generators. -/
theorem quotient_fixed (sep : Separated S (36*r)) (hr : 0 ≤ r)
    (sub : J ⊆ ball S r) {x y : A n} (hx : x ∈ J) (hy : y ∈ J) (ne : x ≠ y) :
    ((univ.filter (fun z => (y*x⁻¹).val z = z)).card : ℝ) ≤ (n:ℝ)^(99/100:ℝ) := by
  have len := mem_ball_mul hr hr (sub hy) (mem_ball_inv (sub hx))
  have nontrivial : y*x⁻¹ ≠ 1 := fun h => ne (mul_inv_eq_one.mp h).symm
  have eq : univ.filter (fun z => (y*x⁻¹).val z = z) = fixed (y*x⁻¹) := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_fixed]
  rw [eq]
  exact (sep _ (ball_mono (by linarith) len) nontrivial).le

/-- Interchange the outer draw with two independent uniform draws.
Even a singleton fibre is allowed. The diagonal costs exactly the
conditional event probability times the reciprocal cardinality. -/
theorem two_draw_bound (hj : J.Nonempty) (E : A n → Prop)
    (f : A n → A n → A n → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (diag : ∀ v x, f v x x ≤ 1)
    (other : ∀ x ∈ J, ∀ y ∈ J, x ≠ y →
      ν.mean (fun v => bit (E v) * f v x y) ≤ ν.prob E * d) :
    ν.mean (fun v => bit (E v) * (Law.uniform hj).mean (fun x =>
      (Law.uniform hj).mean (fun y => f v x y))) ≤ ν.prob E * ((J.card:ℝ)⁻¹+d) := by
  let ρ := Law.uniform hj
  let g (v x y : A n) := bit (E v) * f v x y
  have point (x : A n) (hx : x ∈ J) (y : A n) (hy : y ∈ J) :
      ν.mean (fun v => g v x y) ≤ ν.prob E * (bit (y = x) + d) := by
    by_cases eq : x = y
    · subst y
      rw [bit_yes rfl]
      refine le_trans (b := ν.prob E) ?_
        (le_mul_of_one_le_right (ν.prob_nonneg _) (le_add_of_nonneg_right hd))
      exact ν.mono (fun v _ => mul_le_of_le_one_right (bit_pos _) (diag v x))
    rw [bit_no (Ne.symm eq), zero_add]
    exact other x hx y hy eq
  have mass (x : A n) (hx : x ∈ J) : ρ.mean (fun y => bit (y = x)) = (J.card:ℝ)⁻¹ := by
    change (J.card:ℝ)⁻¹ * ∑ y ∈ J, bit (y = x) = _
    rw [sum_eq_single_of_mem x hx (fun _ _ ne => bit_no ne), bit_yes rfl, mul_one]
  change ν.mean (fun v => bit (E v) * ρ.mean (fun x => ρ.mean (fun y => f v x y))) ≤ _
  simp_rw [← ρ.scale]
  rw [ν.swap ρ (fun v x => ρ.mean (g v x))]
  apply ρ.cap
  intro x hx
  rw [ν.swap ρ (fun v => g v x)]
  refine (ρ.mono (point x hx)).trans_eq ?_
  rw [ρ.scale,ρ.mean_add,mass x hx,ρ.const]

/-- Lemma 10.3 in event-weighted form. Exact marginals through 2k
suffice for each possible inverse prefix, with no degree restriction
on the number of elements in the fibre J. -/
theorem conditional (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hp : p ≤ k) (hq : q = k/25) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (sep : Separated S (36*r)) (hr : 0 ≤ r) (sub : J ⊆ ball S r) (hj : J.Nonempty) :
    ν.mean (fun v => bit (v • R = P) * energy (gram (Law.uniform hj) (shifted u v))) ≤
      ν.prob (fun v => v • R = P) * ((J.card:ℝ)⁻¹ + (n:ℝ)^(-(9/1000:ℝ)*q)) := by
  simp_rw [gram_identity hj u]
  refine two_draw_bound (ν:=ν) (d:=(n:ℝ)^(-(9/1000:ℝ)*q)) hj (fun v => v • R = P)
    (fun v x y => (∑ z, u (v • z) * u (v • ((y*x⁻¹).val • z)))^2)
    (by positivity) (fun v x => gram_diag (x:=x) norm v rfl) ?_
  intro x hx y hy ne
  exact pair exacts big hk small hp hq P R hu norm off (y*x⁻¹).val
    (quotient_fixed sep hr sub hx hy ne)

open Classical

/-- The displayed conditional form (10.4). Every prefix prescription
has positive mass under the exact law. -/
theorem given_prefix (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hp : p ≤ k) (hq : q = k/25) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (sep : Separated S (36*r)) (hr : 0 ≤ r) (sub : J ⊆ ball S r) (hj : J.Nonempty) :
    ∃ h : 0 < ν.prob (fun v => v • R = P),
      (ν.givenEvent h).mean (fun v => energy (gram (Law.uniform hj) (shifted u v))) ≤
        (J.card:ℝ)⁻¹ + (n:ℝ)^(-(9/1000:ℝ)*q) := by
  have pin := mix_point (exacts p (by omega)) R P
  rw [slots_card, zero_mul, abs_nonpos_iff, sub_eq_zero] at pin
  have pos : 0 < ν.prob (fun v => v • R = P) := by
    exact (inv_pos.mpr (slots_pos (show p ≤ n by omega))).trans_eq pin.symm
  refine ⟨pos, ?_⟩
  exact (inv_mul_le_iff₀ pos).mpr
    (conditional exacts big hk small hp hq P R hu norm off sep hr sub hj)

end Babai.Alt.Reading.Arrow
end
