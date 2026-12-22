import Reduction.FourthBase

/-! An independent pair of draws counts the squared kernel entries.
Agreement on an ordered tuple means that every label is fixed by the quotient. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Fourth
open Classical
variable {n h : ℕ}

private lemma count_equal (X Y : A n) :
    ∑ y : Tuples n h, bit (Y • y = X • y) ≤ ((fixed (X⁻¹*Y)).card:ℝ)^h := by
  let D := univ.filter (fun y : Tuples n h => Y • y = X • y)
  have fix (y : ↥D) : (X⁻¹*Y) • y.val = y.val := by
    refine (mul_smul X⁻¹ Y y.val).trans (inv_smul_eq_iff.mpr ?_)
    exact (mem_filter.mp y.property).2
  let code : ↥D → Fin h → ↥(fixed (X⁻¹*Y)) := fun y i =>
    ⟨y.val i, mem_fixed.mpr (congrArg (fun z : Tuples n h => z i) (fix y))⟩
  have inj : Function.Injective code := by
    intro y z e
    exact Subtype.ext (Function.Embedding.ext fun i => congrArg Subtype.val (congrFun e i))
  have c := Fintype.card_le_of_injective code inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at c
  rw [bit_sum,← Nat.cast_pow]
  exact Nat.cast_le.mpr c

private lemma kernel_pair {J : Finset (A n)} (ν : Law J) :
    Ksize h ν = ν.mean (fun X => ν.mean (fun Y =>
      ∑ y : Tuples n h, bit (Y • y = X • y))) := by
  unfold Ksize
  have inner (X : A n) : ν.mean (fun Y =>
      ∑ y : Tuples n h, bit (Y • y = X • y)) = ∑ y : Tuples n h, ν.kernel (X • y) y :=
    ν.linear_sum univ (fun y Y => bit (Y • y = X • y))
  simp_rw [inner]
  rw [ν.linear_sum univ (fun y X => ν.kernel (X • y) y)]
  apply sum_congr rfl
  intro y _
  simp only [sq]
  exact ν.kernel_apply (fun z => ν.kernel z y) y

theorem kernel_count {n h : ℕ} {S : Finset (A n)} {r : ℝ} (hr : 0 ≤ r)
    (sep : Separated S (36*r)) (J : Finset (A n)) (sub : J ⊆ ball S r) (hj : J.Nonempty) :
    Ksize h (Law.uniform hj) ≤ ((n:ℝ)^(99/100:ℝ))^h + (n:ℝ)^h / J.card := by
  let ν := Law.uniform hj
  rw [kernel_pair]
  apply ν.cap
  intro X hx
  have mass : ν.mean (fun Y => bit (Y = X)) = (J.card:ℝ)⁻¹ := by
    change (J.card:ℝ)⁻¹ * ∑ Y ∈ J, bit (Y = X) = _
    rw [sum_eq_single_of_mem X hx (fun _ _ ne => bit_no ne),bit_yes rfl,mul_one]
  have price : ν.mean (fun Y => ((n:ℝ)^(99/100:ℝ))^h + (n:ℝ)^h * bit (Y = X)) =
      ((n:ℝ)^(99/100:ℝ))^h + (n:ℝ)^h / J.card := by
    rw [ν.mean_add,ν.const,ν.scale,mass,div_eq_mul_inv ((n:ℝ)^h)]
  refine le_trans ?_ price.le
  apply ν.mono
  intro Y hy
  refine (count_equal X Y).trans ?_
  by_cases e : Y = X
  · rw [bit_yes e,mul_one]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (by simpa using card_le_univ (fixed (X⁻¹*Y)))
  rw [bit_no e,mul_zero,add_zero]
  have mem := mem_ball_mul hr hr (mem_ball_inv (sub hx)) (sub hy)
  have ne : X⁻¹*Y ≠ 1 := fun eq => e (inv_mul_eq_one.mp eq).symm
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (sep _ (ball_mono (by linarith) mem) ne).le _

end Babai.Alt.Fourth
end
