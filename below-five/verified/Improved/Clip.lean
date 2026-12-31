import Improved.Range

/-!
# A robust separating test

Truncation at Q^3 costs only a third moment. This avoids having to
control the largest row count under the short-word law.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

def separates (G H : Arcs n) (W : Finset (Fin n)) (x y : Fin n) (σ : Sym n) :=
  count H W y σ < count G W x σ ∨ count H W x σ < count G W y σ

lemma one_side {a b c M : ℝ} (b0 : 0 ≤ b) (ab : b ≤ a) (bc : b ≤ c)
    (p : 0 ≤ M) {E : Prop} (e : c < a → E) :
    M*(a-b)^2 ≤ a^3 + M^3*bit E + M^2*(c-b) := by
  have a0 := b0.trans ab
  have x := bit_pos E
  have y := sub_nonneg.mpr bc
  rcases le_total M a with u|u
  · have w := mul_le_mul u (pow_le_pow_left₀ (sub_nonneg.mpr ab)
      (sub_le_self a b0) 2) (sq_nonneg _) a0
    linarith only [w,mul_nonneg (pow_nonneg p 3) x,mul_nonneg (sq_nonneg M) y]
  have d := (sub_le_self a b0).trans u
  have z : a-b ≤ M*bit E+(c-b) := by
    rcases le_or_gt a c with he|he
    · linarith only [mul_nonneg p x,he]
    rw [bit_yes (e he)]
    linarith only [d,y]
  have w := mul_le_mul (mul_le_mul_of_nonneg_left d p) z (sub_nonneg.mpr ab)
    (mul_nonneg p p)
  linarith only [w,pow_nonneg a0 3]

lemma count_nonneg (G : Arcs n) (W : Finset (Fin n)) (x : Fin n) (σ : Sym n) :
    0 ≤ count G W x σ := tally_nn ..

lemma count_mono (sub : G ⊆ H) (W : Finset (Fin n)) (x : Fin n) (σ : Sym n) :
    count G W x σ ≤ count H W x σ :=
  sum_le_sum fun _ _ => bit_mono fun e => row_iff.mpr (sub (row_iff.mp e))

lemma clip_count (sub : G ⊆ H) (W : Finset (Fin n)) (x y : Fin n) (σ : Sym n)
    (M : ℝ) (p : 0 ≤ M) :
    M*(count G W x σ-count G W y σ)^2 ≤
      count G W x σ^3+count G W y σ^3 + M^3*bit (separates G H W x y σ) +
      M^2*((count H W x σ-count G W x σ)+(count H W y σ-count G W y σ)) := by
  have c := count_mono sub W x σ
  have d := count_mono sub W y σ
  rcases le_total (count G W y σ) (count G W x σ) with b|b
  · have t := one_side (count_nonneg ..) b d p (E:=separates G H W x y σ) Or.inl
    linarith only [t,pow_nonneg (count_nonneg G W y σ) 3,
      mul_nonneg (sq_nonneg M) (sub_nonneg.mpr c)]
  have t := one_side (count_nonneg ..) b c p (E:=separates G H W x y σ) Or.inr
  linarith only [t,pow_nonneg (count_nonneg G W x σ) 3,
    mul_nonneg (sq_nonneg M) (sub_nonneg.mpr d)]

lemma recover_probability {z e p : ℝ} (low : Q⁻¹ ≤ z) (u : e*Q^3 ≤ 1/10000)
    (w : Q^3*(1/2*z) ≤ 48*Q^2*z + (Q^3)^3*p + (Q^3)^2*(16*e*z)) : gain ≤ p := by
  have a := Q_pos
  have b := Q_large
  have v := (inv_le_iff_one_le_mul₀ a).mp low
  have c := mul_le_mul_of_nonneg_right b (show 0 ≤ Q^2*z from
    mul_nonneg (sq_nonneg Q) ((inv_pos.mpr a).le.trans low))
  have d := mul_le_mul_of_nonneg_right u
    (show 0 ≤ Q^3*z from mul_nonneg (pow_nonneg a.le _) ((inv_pos.mpr a).le.trans low))
  have r : (Q^3)^3*gain = Q := by
    unfold gain
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < (Q^3)^3 by positivity)
  rw [r]
  linarith only [w,c,d,mul_le_mul_of_nonneg_left v (sq_nonneg Q),
    mul_le_mul_of_nonneg_left b a.le,a]

end Diameter250.Initial
