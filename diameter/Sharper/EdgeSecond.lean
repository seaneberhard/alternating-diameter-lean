import EdgeSetup

/-! Second moment for directed edges with distinct tails and distinct heads.
For each edge, at most three choices of the other edge share an endpoint. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.EdgeSecond
open EdgeSetup
variable {n : ℕ} {B : Finset (A n)} {μ : Babai.Law B}

private lemma count (T : Finset (Fin n)) (P : Fin n → A n → Prop)
    [∀ x, DecidablePred fun i => P i x] (D : Fin n → Finset (Fin n))
    (hd : ∀ i, (D i).card ≤ 3) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i j, j ∉ D i → μ.prob (fun x => P i x ∧ P j x) ≤ r) :
    μ.mean (fun x => ((T.filter fun i => P i x).card:ℝ)^2) ≤
      3 * μ.mean (fun x => ((T.filter fun i => P i x).card:ℝ)) + T.card^2 * r := by
  classical
  have hb (i) (_hi : i ∈ T) :
      ∑ j ∈ T, μ.prob (fun x => P i x ∧ P j x) ≤ 3 * μ.prob (P i) + T.card*r := by
    have ht (j) (_hj : j ∈ T) :
        μ.prob (fun x => P i x ∧ P j x) ≤ (if j ∈ D i then μ.prob (P i) else 0) + r := by
      by_cases hj : j ∈ D i
      · rw [ite_eq_left hj]
        exact (μ.prob_mono (Q:=P i) (fun _ _ hq => hq.1)).trans (le_add_of_nonneg_right hr)
      rw [ite_eq_right hj,zero_add]
      exact h i j hj
    refine (sum_le_sum ht).trans ?_
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul]
    have hc : ((T.filter fun j => j ∈ D i).card:ℝ) ≤ 3 := by
      exact_mod_cast (card_le_card (show (T.filter fun j => j ∈ D i) ⊆ D i from
        fun _ hj => (mem_filter.mp hj).2)).trans (hd i)
    exact add_le_add_left (mul_le_mul_of_nonneg_right hc (μ.prob_nonneg _)) _
  have hs : μ.mean (fun x => ((T.filter fun i => P i x).card:ℝ)^2) =
      ∑ i ∈ T, ∑ j ∈ T, μ.prob (fun x => P i x ∧ P j x) := by
    unfold Law.prob
    simp_rw [← μ.linear_sum]
    apply μ.congr
    intro x _
    simp only [bit_and,← Finset.mul_sum,← Finset.sum_mul,bit_sum,sq]
  rw [hs,μ.mean_count T P]
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,sq,mul_assoc]

theorem upper (hn : Room n) (law : Mask μ)
    (T : Finset (Fin n)) (R : Finset (Fin n × Fin n)) (f g : Perm (Fin n)) :
    μ.mean (fun V => ((matchesOn T R f g V).card:ℝ)^2) ≤
      3*μ.mean (fun V => ((matchesOn T R f g V).card:ℝ)) +
      ((T.card:ℝ)*R.card)^2*((1+(n:ℝ)⁻¹)*(n.descFactorial 4:ℝ)⁻¹) := by
  let D (i : Fin n) : Finset (Fin n) := {i,f.symm (g i),g.symm (f i)}
  have hd (i) : (D i).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
  unfold matchesOn
  rw [mul_pow,mul_assoc ((T.card:ℝ)^2)]
  apply count T (fun i V => f i ≠ g i ∧ (V.val (f i),V.val (g i)) ∈ R) D hd (by positivity)
  intro i j hj
  have hij : i ≠ j := by
    intro he
    exact hj (mem_insert.mpr (.inl he.symm))
  have ha : f i ≠ g j := by
    intro he
    exact hj (mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (g.eq_symm_apply.mpr he.symm))))
  have hb : f j ≠ g i := by
    intro he
    exact hj (mem_insert_of_mem (mem_insert.mpr (.inl (f.eq_symm_apply.mpr he))))
  by_cases h₁ : f i ≠ g i
  · by_cases h₂ : f j ≠ g j
    · have hu : Uncrossed f g {i,j} := by
        intro x hx y hy
        simp only [mem_insert,mem_singleton] at hx hy
        rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> assumption
      have hk : 2*2 ≤ start n := by have := hn.start_low; omega
      refine le_trans (μ.prob_mono ?_) (law.matches (by positivity) hk
        (show ({i,j} : Finset (Fin n)).card = 2 from card_pair hij) hu R)
      intro V _ hV x hx
      rcases mem_insert.mp hx with hx|hx
      · rw [hx]; exact hV.1.2
      rw [mem_singleton.mp hx]; exact hV.2.2
    refine le_trans (μ.prob_mono (Q:=fun _ => False) (fun _ _ hv => h₂ hv.2.1)) ?_
    simp only [Law.prob,bit_no (show ¬ False from fun h => h),Law.const]
    positivity
  refine le_trans (μ.prob_mono (Q:=fun _ => False) (fun _ _ hv => h₁ hv.1.1)) ?_
  simp only [Law.prob,bit_no (show ¬ False from fun h => h),Law.const]
  positivity

end Diameter250.Faster.Independent.EdgeSecond
end
