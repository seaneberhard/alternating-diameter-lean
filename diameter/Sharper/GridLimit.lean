import GridExclusion
import GridPrice
import GridVolume
import TensorRatio

/-!
In Section 5 take P to be the free input positions. Apply `test` to the
clipped array using the entry bound, or to a joined array with at least
four inputs using only its line bounds. The threshold for n depends on
the fixed input type, the line bound A and the retained mass m. The
choices of the generating set, ball radius, pair law and array are uniform.
-/

noncomputable section
open Real Filter Finset GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.GridLimit
open Diameter250.Faster.Independent.Core

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {A m : ℝ}

omit [Fintype P] [Nonempty P] in
private lemma entry {n : ℕ} {X : Arr P n} (line : lines X A) (z : Input P n) (i : Fin n) :
    X z i ^ 2 ≤ A := by
  exact (single_le_sum (f := fun a => X z a ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (line.1 z)

theorem test (hq : 2 ≤ Fintype.card P) (hA : 1 ≤ A) (hm : 0 < m) (hm1 : m ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {S B : Finset (Babai.Alt.A n)} {μ : Babai.Law B}
      {X : Arr P n} {R : ℝ},
      NeedsMixing S → 0 ≤ R → 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2) →
      (n:ℝ)^(252/1000:ℝ) ≤ volume S R → μ.Mixes (Tuples n 2) (precision n 2) →
      lines X A → m ≤ mass X - centre X →
      ((∀ z i, X z i ^ 2 ≤ (n:ℝ)^(-(499/1000:ℝ))) ∨ 4 ≤ Fintype.card P) →
      m^2 / (10^6 * A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  filter_upwards [eventually_room, GridVolume.nonzero, GridVolume.matching (Fintype.card P),
    TensorRatio.grid_tail, GridPrice.grid_price hq (show 0 < m/16 by positivity) hA]
    with n hn nz matchBound conf price
  intro _ S B μ X R far hr short vol mix line low cases
  let _ : NeZero (GridVolume.l n) := nz.1
  let _ : NeZero (GridVolume.K n) := nz.2
  obtain ⟨D, hD, pos, size⟩ : ∃ D : ℝ, (∀ z i, X z i ^ 2 ≤ D) ∧ 0 ≤ D ∧
      (D ≤ (n:ℝ)^(-(499/1000:ℝ)) ∨ (4 ≤ Fintype.card P ∧ D ≤ A)) := by
    rcases cases with clipped | wide
    · exact ⟨_, clipped, by positivity, Or.inl le_rfl⟩
    · exact ⟨A, entry line, zero_le_one.trans hA, Or.inr ⟨wide, le_rfl⟩⟩
  exact GridExclusion.exclude (l := GridVolume.l n) (K := GridVolume.K n)
    hn far hr short (matchBound vol) mix line hD hA hm hm1 low (price D pos size) conf


private lemma decays (C : ℝ) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, C / (n : ℝ)^a ≤ δ := by
  filter_upwards [eventually_room, absorb (C/δ) ha] with n hn h
  rw [div_le_iff₀ (rpow_pos_of_pos hn.pos _), mul_comm]
  exact (div_le_iff₀ hδ).mp h

/-- A version for smaller balls with many free inputs. For example, volume
exponent .101 and list exponent .1005 suffice for ten inputs with b = 0,
or for five inputs with the same clipping exponent .499 as above. -/
theorem test_at {a b c : ℝ} (ha : 0 < a) (hc : a + 1/10^12 ≤ c)
    (hq : 1 < a * (Fintype.card P : ℝ) + b)
    (hA : 1 ≤ A) (hm : 0 < m) (hm1 : m ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {S B : Finset (Babai.Alt.A n)} {μ : Babai.Law B}
      {X : Arr P n} {R : ℝ},
      NeedsMixing S → 0 ≤ R → 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2) →
      (n:ℝ)^c ≤ volume S R → μ.Mixes (Tuples n 2) (precision n 2) →
      lines X A → m ≤ mass X - centre X → (∀ z i, X z i ^ 2 ≤ A*(n:ℝ)^(-b)) →
      m^2 / (10^6 * A) ≤ (words S R).ex (err X) + μ.mean (err X) := by
  have hδ : 0 < (m/16)^2/32 := by positivity
  filter_upwards [eventually_room, GridVolume.nonzero,
    GridVolume.matching_at (Fintype.card P) ha.le hc, TensorRatio.grid_tail,
    decays ((Fintype.card P : ℝ) * (4*A)^2) hδ ha,
    decays (16*A^2) hδ (sub_pos.mpr hq)] with n hn nz matchBound conf h₁ h₂
  intro _ S B μ X R far hr short vol mix line low hd
  let l := ⌈(n:ℝ)^a⌉₊
  let _ : NeZero l := ⟨(Nat.ceil_pos.mpr (rpow_pos_of_pos hn.pos _)).ne'⟩
  let _ : NeZero (GridVolume.K n) := nz.2
  refine GridExclusion.exclude (l := l) (K := GridVolume.K n)
    hn far hr short (matchBound vol) mix line hd hA hm hm1 low ?_ conf
  have hp := hn.pos
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have width : (n:ℝ)^a ≤ (l:ℝ) := Nat.le_ceil _
  have first : (Fintype.card P:ℝ) * (4*A)^2 / l ≤ (m/16)^2/32 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) width).trans h₁
  have second : 16*(A*(n:ℝ)^(-b))*A*n / (l:ℝ)^Fintype.card P ≤ (m/16)^2/32 := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (rpow_pos_of_pos hp a).le width (Fintype.card P))).trans
    calc
      _ = 16*A^2 * ((n:ℝ)^(-b) * n / ((n:ℝ)^a)^Fintype.card P) := by ring
      _ = 16*A^2 / (n:ℝ)^(a * (Fintype.card P:ℝ) + b - 1) := by
        rw [← rpow_add_one hp.ne', ← rpow_mul_natCast hp.le, ← rpow_sub hp,
          div_eq_mul_inv, ← rpow_neg hp.le]
        ring_nf
      _ ≤ _ := h₂
  linarith only [first, second]

end Diameter250.Faster.Independent.GridLimit
end
