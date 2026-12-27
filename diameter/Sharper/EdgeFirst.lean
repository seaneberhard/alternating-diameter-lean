import EdgeSetup

/-! First moment of the count from moving letters. At most n target
pairs lie on the diagonal, so the estimate works for every relation. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt Equiv
namespace Diameter250.Faster.Independent.EdgeFirst
open EdgeSetup

variable {n : ℕ} {B : Finset (A n)} {μ : Babai.Law B}

private lemma pair_mem (μ : Babai.Law B) (z : A n → Fin n × Fin n)
    (D : Finset (Fin n × Fin n)) :
    μ.prob (fun V => z V ∈ D) = ∑ p ∈ D, μ.prob (fun V => z V = p) := by
  rw [← μ.mean_count D (fun p V => z V = p)]
  apply μ.congr
  intro V _
  rw [Finset.filter_eq]
  by_cases e : z V ∈ D <;> simp [e]

private lemma off_count (R : Finset (Fin n × Fin n)) :
    (R.card:ℝ) - n ≤ ((R.filter fun p => p.1 ≠ p.2).card:ℝ) := by
  have sub : (R.filter fun p => ¬ p.1 ≠ p.2) ⊆
      (univ : Finset (Fin n)).image (fun i => (i,i)) := by
    rintro ⟨a,b⟩ hab
    have e : a = b := not_not.mp (mem_filter.mp hab).2
    subst b
    exact mem_image_of_mem _ (mem_univ a)
  have cap := (card_le_card sub).trans card_image_le
  rw [card_univ,Fintype.card_fin] at cap
  have tot := card_filter_add_card_filter_not (s:=R) (fun p => p.1 ≠ p.2)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show R.card ≤ (R.filter fun p => p.1 ≠ p.2).card + n by omega)

lemma one_pair (hn : Room n) (law : Mask μ) (R : Finset (Fin n × Fin n))
    {x y : Fin n} (ne : x ≠ y) :
    (1-(n:ℝ)⁻¹)*(((R.card:ℝ) - n) / (n:ℝ)^2) ≤
      μ.prob (fun V => (V.val x, V.val y) ∈ R) := by
  let D := R.filter fun p => p.1 ≠ p.2
  have pos : 0 ≤ 1-(n:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn.one.le)
  have np : 0 < (n.descFactorial 2:ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by have := hn.size; omega))
  have compare : ((n:ℝ)^2)⁻¹ ≤ (n.descFactorial 2:ℝ)⁻¹ := by
    apply inv_anti₀ np
    exact_mod_cast Nat.descFactorial_le_pow n 2
  have each (p : Fin n × Fin n) (hp : p ∈ D) :
      (1-(n:ℝ)⁻¹) * ((n:ℝ)^2)⁻¹ ≤ μ.prob (fun V => (V.val x,V.val y) = p) := by
    have h₂ : 2 ≤ start n := by have := hn.start_low; omega
    apply (mul_le_mul_of_nonneg_left compare pos).trans
    apply (Spread.lower law h₂ (pair x y ne) (pair p.1 p.2 (mem_filter.mp hp).2)).trans
    apply μ.prob_mono
    intro V _ h
    exact Prod.ext (pair_eq.mp h).1 (pair_eq.mp h).2
  apply le_trans _ (μ.prob_mono (P:=fun V => (V.val x,V.val y) ∈ D)
    (fun _ _ h => (mem_filter.mp h).1))
  rw [pair_mem μ (fun V => (V.val x,V.val y)) D]
  apply le_trans _ (sum_le_sum (s:=D) each)
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (off_count R) (sq_nonneg (n:ℝ))) pos).trans
  unfold D
  exact le_of_eq (by ring)

theorem lower (hn : Room n) (law : Mask μ) (T : Finset (Fin n))
    (R : Finset (Fin n × Fin n)) (f g : Equiv.Perm (Fin n)) :
    (1-(n:ℝ)⁻¹)*(((T.filter fun z => f z ≠ g z).card:ℝ) * ((R.card:ℝ) - n) / (n:ℝ)^2) ≤
      μ.mean (fun V => ((matchesOn T R f g V).card:ℝ)) := by
  let D := T.filter fun z => f z ≠ g z
  have e (V : A n) :
      matchesOn T R f g V = D.filter (fun z => (V.val (f z),V.val (g z)) ∈ R) := by
    ext z
    simp only [matchesOn, D, mem_filter, and_assoc]
  simp_rw [e]
  rw [μ.mean_count D (fun z V => (V.val (f z),V.val (g z)) ∈ R)]
  apply le_trans _ (sum_le_sum (s:=D) fun z hz =>
    one_pair hn law R (x:=f z) (y:=g z) (mem_filter.mp hz).2)
  rw [sum_const, nsmul_eq_mul]
  unfold D
  exact le_of_eq (by ring)

end Diameter250.Faster.Independent.EdgeFirst
end
