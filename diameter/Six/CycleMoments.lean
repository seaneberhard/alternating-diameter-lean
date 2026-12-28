import Six.CycleConcentration

/-! The directed-edge moments from Sharper/EdgeFirst.lean and
Sharper/EdgeSecond.lean, with the opening law written out. The same estimates
apply at the shorter interval in paper.tex, lines 128–136. -/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm Diameter250
namespace Six.CycleMoments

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

lemma one_pair (hn : Room n) (law : Spread μ (fun g => g) (start n) (n:ℝ)⁻¹) (R : Finset (Fin n × Fin n))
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

theorem lower (hn : Room n) (law : Spread μ (fun g => g) (start n) (n:ℝ)⁻¹) (T : Finset (Fin n))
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

theorem upper (hn : Room n) (law : Spread μ (fun g => g) (start n) (n:ℝ)⁻¹)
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

end Six.CycleMoments
end
