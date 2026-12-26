import Reduction.ReadArrowConditional
import Thirteen.Account
import Faster.Arrow

/-! §6. The trace estimate for a uniform draw from a nonempty record
fibre, with the inverse prefix prescribed. The event-weighted form
allows summation over any set of compatible inverse prefixes. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Diameter250.XIII

variable {n k p q : ℕ} {C S J : Finset (A n)} {ν : Law C}
  {u : Tuples n q → ℝ} {r : ℝ}

private lemma quotient_fixed13 (sep : Separated804 S (100*r)) (hr : 0 ≤ r)
    (sub : J ⊆ ball S r) {x y : A n} (hx : x ∈ J) (hy : y ∈ J) (ne : x ≠ y) :
    ((univ.filter (fun z => (y*x⁻¹).val z = z)).card : ℝ) ≤ (n:ℝ)^(804/1000:ℝ) := by
  have len := mem_ball_mul hr hr (sub hy) (mem_ball_inv (sub hx))
  have nontrivial : y*x⁻¹ ≠ 1 := fun h => ne (mul_inv_eq_one.mp h).symm
  have eq : univ.filter (fun z => (y*x⁻¹).val z = z) = fixed (y*x⁻¹) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_fixed]
  rw [eq]
  exact (sep _ (ball_mono (by linarith only [hr]) len) nontrivial).le

/-- The two uniform draws agree with probability exactly the reciprocal
of the fibre size, independently of the inverse prefix. -/
theorem conditional13_of_big (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (hk : 10000 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hp : p ≤ k) (hq : q = (146*k + 999)/1000) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (sep : Separated804 S (100*r)) (hr : 0 ≤ r) (sub : J ⊆ ball S r) (hj : J.Nonempty) :
    ν.mean (fun v => bit (v • R = P) * energy (gram (Law.uniform hj) (shifted u v))) ≤
      ν.prob (fun v => v • R = P) * ((J.card:ℝ)⁻¹ + 2 * (n:ℝ)^(-(1896/10000:ℝ)*q)) := by
  simp_rw [gram_identity hj u]
  refine two_draw_bound (ν:=ν) (d:=2 * (n:ℝ)^(-(1896/10000:ℝ)*q)) hj (fun v => v • R = P)
    (fun v x y => (∑ z, u (v • z) * u (v • ((y*x⁻¹).val • z)))^2)
    (by positivity) (fun v x => gram_diag (x:=x) norm v rfl) ?_
  intro x hx y hy ne
  exact pair13 exacts big hk small hp hq P R hu norm off (y*x⁻¹).val
    (quotient_fixed13 sep hr sub hx hy ne)

private lemma four_mul13 (hn : Diameter250.Room n) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ)) :
    4*k ≤ n := by
  have hlog : 2 ≤ log (n:ℝ) := by linarith only [hn.long]
  have h : 4 ≤ log (n:ℝ)^10 :=
    (by norm_num : (4:ℝ) ≤ 2^10).trans (pow_le_pow_left₀ (by norm_num) hlog 10)
  have b := hn.power (by norm_num : (2:ℝ)/1000 + 1/10^12 ≤ 1)
  rw [rpow_one] at b
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  exact (mul_le_mul h small (by positivity) (by positivity)).trans b

theorem conditional13 (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (hn : Diameter250.Room n) (hk : 10000 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hp : p ≤ k) (hq : q = (146*k + 999)/1000) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (sep : Separated804 S (100*r)) (hr : 0 ≤ r) (sub : J ⊆ ball S r) (hj : J.Nonempty) :
    ν.mean (fun v => bit (v • R = P) * energy (gram (Law.uniform hj) (shifted u v))) ≤
      ν.prob (fun v => v • R = P) * ((J.card:ℝ)⁻¹ + 2 * (n:ℝ)^(-(1896/10000:ℝ)*q)) :=
  conditional13_of_big exacts (four_mul13 hn small) hk small hp hq P R hu norm off sep hr sub hj

open Classical

/-- Dividing by the positive probability of an individual prescription
gives the corresponding estimate for the conditional law. -/
theorem given_prefix13 (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (hn : Diameter250.Room n) (hk : 10000 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hp : p ≤ k) (hq : q = (146*k + 999)/1000) (P R : Tuples n p)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (sep : Separated804 S (100*r)) (hr : 0 ≤ r) (sub : J ⊆ ball S r) (hj : J.Nonempty) :
    ∃ h : 0 < ν.prob (fun v => v • R = P),
      (ν.givenEvent h).mean (fun v => energy (gram (Law.uniform hj) (shifted u v))) ≤
        (J.card:ℝ)⁻¹ + 2 * (n:ℝ)^(-(1896/10000:ℝ)*q) := by
  have big := four_mul13 hn small
  have pin := mix_point (exacts p (by omega)) R P
  rw [slots_card, zero_mul, abs_nonpos_iff, sub_eq_zero] at pin
  have pos : 0 < ν.prob (fun v => v • R = P) :=
    (inv_pos.mpr (slots_pos (show p ≤ n by omega))).trans_eq pin.symm
  refine ⟨pos, ?_⟩
  exact (inv_mul_le_iff₀ pos).mpr
    (conditional13_of_big exacts big hk small hp hq P R hu norm off sep hr sub hj)

end Babai.Alt.Reading.Arrow
end
