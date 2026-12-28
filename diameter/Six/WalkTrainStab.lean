import Six.WalkStabiliser

/-! The stabiliser bounds in the promotion (paper.tex, lines 676–681,
1480–1482, 2246–2250 and 3229–3234). We charge the loss from taking short
differences at index zero to the first step. This gives an exact initial
inequality for the two sums in the list bound. -/

open Finset Real Six.WalkStabiliser Six.TraceShort Six.RouteCoset

namespace Six.WalkTrainStab
noncomputable section

def K (i : ℕ) : ℝ := 4.86 * 1.434 ^ i - 2.445

theorem K_ge (i : ℕ) : 1 ≤ K i := by
  unfold K
  linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.434) (n := i)]

theorem K_gap (i : ℕ) : 1.415 * K i + 0.001 ≤ K (i+1) - 1 := by
  unfold K
  rw [pow_succ]
  linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.434) (n := i)]

theorem K_mono : Monotone K := by
  apply monotone_nat_of_le_succ
  intro i
  linarith only [K_gap i, K_ge i]

variable {G V X : Type*} [Group G] [Fintype G] [DecidableEq G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DecidableEq X] [MulAction G X]
  (m : WalkStabiliser.Metric G V)

/-- Use one fibre for each choice of a positive multiplier and the
resulting element of the stabiliser. The multiplier can depend on the word. -/
theorem step (x : X) (u w : G) {r : ℝ} (hr : 0 < r) {T : Finset X}
    (hT : T ⊆ orbit m x r) (d : ℕ) (hfix : ∀ y ∈ T, u ^ d • y = y)
    (hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → len m (u ^ (j*d)) ≤ 0.001 * r)
    (i M : ℕ) (hlift : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 →
      Lifts w (u ^ (j*d)) (ball m (K i * r)) M) :
    (fixers m x ((K i - 1) * r)).card * T.card ≤
      (fixers m x ((K (i+1) - 1) * r)).card * maxSlice w (ball m (K i * r)) *
        (10000 * M) := by
  let S := ball m (K i * r)
  let H := fixers m x ((K (i+1) - 1) * r)
  let I := Icc (1 : ℕ) 10000 ×ˢ H
  let F := fun p : ℕ × G => fibre (u ^ (p.1*d)) S p.2
  have hsub : (S.filter fun g => g • x ∈ T) ⊆ I.biUnion F := by
    intro g hg
    obtain ⟨hb, hy⟩ := mem_filter.mp hg
    obtain ⟨j, hj, hj', hc⟩ := short_conjugate m.ρ m.z m.L m.sub m.inv m.pos g u d hsmall
    have hv : conjugate (u ^ (j*d)) g ∈ H := by
      refine mem_filter.mpr ⟨(mem_ball m).mpr ?_, ?_⟩
      · have hg' : ell m.ρ m.z m.L m.R g ≤ K i * r := (mem_ball m).mp hb
        refine hc.trans ?_
        linarith only [hg', mul_le_mul_of_nonneg_right (K_gap i) hr.le]
      · rw [conjugate, mul_smul, mul_smul, fixed_by_multiple u d j (hfix _ hy), inv_smul_smul]
    exact mem_biUnion.mpr ⟨(j, conjugate (u ^ (j*d)) g),
      mem_product.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,hv⟩, mem_filter.mpr ⟨hb,rfl⟩⟩
  have hbound (p : ℕ × G) (hp : p ∈ I) : (F p).card ≤ maxSlice w S * M := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_product.mp hp).1
    exact (hlift p.1 h₁ h₂).bound p.2
  rw [sub_mul, one_mul]
  refine (disjoint m x hT).trans <| (card_le_card hsub).trans <| card_biUnion_le.trans ?_
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const, smul_eq_mul, show I.card = 10000 * H.card by rw [card_product, Nat.card_Icc]]
  exact le_of_eq (by change 10000 * H.card * (maxSlice w S * M) = H.card * maxSlice w S * (10000 * M)
                     ac_rfl)

/-- The logarithmic orbit and stabiliser data used in the promotion. -/
theorem stabiliser (x : X) (u w : G) {r : ℝ} (hr : 0 < r) {T : Finset X}
    (hT : T ⊆ orbit m x r) (hne : T.Nonempty) (d : ℕ) (hfix : ∀ y ∈ T, u ^ d • y = y)
    (hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → len m (u ^ (j*d)) ≤ 0.001 * r)
    {M N : ℕ} (hM : 0 < M) (hlift : ∀ i < N, ∀ j : ℕ, 1 ≤ j → j ≤ 10000 →
      Lifts w (u ^ (j*d)) (ball m (K i * r)) M) :
    ∃ H : ℕ → ℝ, ∃ O : ℝ, log ((ball m r).card : ℝ) ≤ H 0 + O ∧
      (∀ i, i ≤ N → H i + O ≤ log ((ball m (K i * r)).card : ℝ)) ∧
      (∀ i, i < N → H i + log (T.card : ℝ) ≤ H (i+1) +
        log (maxSlice w (ball m (K i * r)) : ℝ) + (log 1000 + log (10000 * (M:ℝ)))) := by
  let O := log ((orbit m x r).card : ℝ)
  let F (i : ℕ) := log ((fixers m x ((K i - 1) * r)).card : ℝ)
  let H (i : ℕ) := if i = 0 then log ((ball m r).card : ℝ) - O else F i
  have hfixpos (i : ℕ) : 0 < ((fixers m x ((K i - 1) * r)).card : ℝ) := by
    exact_mod_cast fixers_pos m x (mul_nonneg (sub_nonneg.mpr (K_ge i)) hr.le)
  have horb : 0 < ((orbit m x r).card : ℝ) := by
    exact_mod_cast card_pos.mpr (hne.mono hT)
  have hcard : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr hne
  have hvol : 0 < ((ball m r).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (ball m r).Nonempty from ⟨1, ball_one m hr.le⟩)
  have hH (i : ℕ) : H i ≤ F i + log 1000 := by
    by_cases hi : i = 0
    · subst i
      have hinit := log_le_log hvol (Nat.cast_le (α := ℝ) |>.mpr (initial m x hr))
      rw [show WalkIntegral.A 0 = K 0 by norm_num [WalkIntegral.A, K],
        Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul
        (mul_pos (by norm_num) (hfixpos 0)).ne' horb.ne', log_mul (by norm_num) (hfixpos 0).ne'] at hinit
      simp only [H, O, F, ite_true]
      linarith only [hinit]
    · simp only [H, ite_eq_right hi]
      exact le_add_of_nonneg_right (log_nonneg (by norm_num))
  refine ⟨H,O, by simp [H], ?_, ?_⟩
  · intro i _
    by_cases hi : i = 0
    · subst i
      simp only [H, ite_true, sub_add_cancel]
      exact log_le_log hvol (Nat.cast_le.mpr (card_le_card (ball_mono m
        (le_mul_of_one_le_left hr.le (K_ge 0)))))
    · have hc : (fixers m x ((K i - 1) * r)).card * (orbit m x r).card ≤
          (ball m (K i * r)).card := by
        rw [sub_mul, one_mul]
        exact (disjoint m x (Subset.refl _)).trans (card_le_card (filter_subset _ _))
      simp only [H, ite_eq_right hi, F, O]
      rw [← log_mul (hfixpos i).ne' horb.ne']
      exact log_le_log (mul_pos (hfixpos i) horb) (by exact_mod_cast hc)
  · intro i hi
    have hpos := mul_nonneg (zero_le_one.trans (K_ge i)) hr.le
    have hq : 0 < (maxSlice w (ball m (K i * r)) : ℝ) := by
      exact_mod_cast maxSlice_pos w (show (ball m (K i * r)).Nonempty from ⟨1, ball_one m hpos⟩)
    have hm : 0 < 10000 * (M : ℝ) := by positivity
    have hc := (Nat.cast_le (α := ℝ)).mpr (step m x u w hr hT d hfix hsmall i M (hlift i hi))
    push_cast at hc
    have hl := log_le_log (mul_pos (hfixpos i) hcard) hc
    rw [log_mul (hfixpos i).ne' hcard.ne',
      log_mul (mul_pos (hfixpos (i+1)) hq).ne' hm.ne',
      log_mul (hfixpos (i+1)).ne' hq.ne'] at hl
    have h0 := hH i
    rw [show H (i+1) = F (i+1) by simp [H]]
    unfold F at h0 ⊢
    linarith only [hl, h0]

end
end Six.WalkTrainStab
