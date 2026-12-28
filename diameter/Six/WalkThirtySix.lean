import Six.WalkOrbit

/-! The thirty-six independent draws in paper.tex lines 2817–2830, retained
in line 3246. We use the probability tail bound for each product and derive the
coefficient involving P* without an asymptotic entropy hypothesis. -/

noncomputable section
namespace Six.WalkThirtySix

open Finset Real Six.WalkList Six.WalkKernel Six.WalkCondition Six.WalkOrbit

/-- Success mass from a linear upper bound on the probability of a long word.
The number 666 is the sum of the integers 1 through 36. -/
def Pstar (a : ℝ) : ℝ := 36 - 666*a

private theorem finish {A P D H : ℝ} (ha : 0 ≤ A) (hp : 15 ≤ P)
    (hl : 0.499998 * A ≤ H) (hcost : 36 * log 3 ≤ 0.00005 * A)
    (h : D < H → H + P*(H-D) - 36*log 3 ≤ A) :
    0.49999 * (1 - 1/P) * A ≤ D := by
  have hp' : 0 < P := by linarith
  by_cases hd : D < H
  · apply le_of_mul_le_mul_left _ hp'
    rw [show P * (0.49999 * (1 - 1/P) * A) = 0.49999 * (P-1) * A by
          field_simp]
    linarith only [mul_le_mul_of_nonneg_left hl hp'.le,
      mul_le_mul_of_nonneg_right hp ha,hl,hcost,h hd,ha]
  · have h1 : 1 - 1/P ≤ 1 := sub_le_self _ (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 ha
    linarith only [h2,ha,hl,hd]

variable {G X : Type*} [Group G] [Fintype G] [DecidableEq G]
  [Fintype X] [DecidableEq X] [MulAction G X]
/-- A finite action, a uniform initial point in S and 36 independent draws. -/
theorem action_list (S : Finset X) [Nonempty S] {B : Finset G}
    (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ)
    (htrace : fixedTrace X (gram μ) ≤ 3/2)
    {a : ℝ} (hc : ∀ m : ℕ, m < 36 →
      1 - ((m:ℝ)+1)*a ≤ retained B (power μ (m+1)))
    (hp : 15 ≤ Pstar a)
    {A D : ℝ} (ha : log (Fintype.card X) ≤ A)
    (hb : 0.499998 * A ≤ log (S.card : ℝ)) (hl : 36 * log 3 ≤ 0.00005 * A)
    (hD : ∀ y, ((images S B y).card : ℝ) ≤ exp D) :
    0.49999 * (1 - 1/Pstar a) * A ≤ D := by
  let : Nonempty X := Nonempty.map (fun x : S => x.val) inferInstance
  rw [trace_gram] at htrace
  have hin (m : ℕ) (x : S) (y : X) : 0 ≤ joint S (power μ m) x y :=
    mul_nonneg (by positivity) ((row_law (power_law hμ m) x.val).1 y)
  have hA := (Real.log_nonneg (show 1 ≤ (Fintype.card X : ℝ) by
    exact_mod_cast Fintype.card_pos (α := X))).trans ha
  apply finish hA hp hb hl
  intro hd
  have h := WalkList.iterate (fun m => joint S (power μ m)) hin
    (fun m => joint_row S (power_law hμ m)) (joint_start (G := G) S).ge
    (fun m => joint_step S μ (power μ m))
    (fun x => (row_law hμ x).1) (fun x => (row_law hμ x).2) htrace hD
    (r := 36) (a := a)
    (fun m hm => (hc m hm).trans (success_lower S hsym (power_law hμ (m+1))))
    (by simpa using sub_nonneg.mpr hd.le)
  rw [Fintype.card_coe] at h
  push_cast at h
  unfold Pstar
  linarith only [ha,h]

/-- Logarithms of the full and restricted tuple counts in the entropy bound. -/
theorem card_bounds {n F t : ℕ}
    (hL : 1000000 ≤ log (n : ℝ)) (ht : 1 ≤ t) (htF : 2 * t ≤ F) (hFn : F ≤ n)
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F : ℝ)) :
    log (n.descFactorial t : ℝ) ≤ t * log (n : ℝ) ∧
    499998 / 1000000 * (t * log (n : ℝ)) ≤ log (F.descFactorial t : ℝ) ∧
    36 * log 3 ≤ 0.00005 * (t * log (n : ℝ)) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hFp : 0 < (F : ℝ) := by exact_mod_cast (show 0 < F by omega)
  have htp : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  refine ⟨?_, ?_, ?_⟩
  · have hp : 0 < (n.descFactorial t : ℝ) := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (show t ≤ n by omega))
    have hmax : (n.descFactorial t : ℝ) ≤ (n : ℝ) ^ t := by
      exact_mod_cast Nat.descFactorial_le_pow n t
    simpa only [log_pow] using log_le_log hp hmax
  · have hhalf : 0 < (F : ℝ) / 2 := half_pos hFp
    have hmin : (F : ℝ) / 2 ≤ ((F + 1 - t : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (show F ≤ (F + 1 - t) * 2 by omega)
    have hpow : ((F : ℝ) / 2) ^ t ≤ (F.descFactorial t : ℝ) := by
      refine (pow_le_pow_left₀ hhalf.le hmin t).trans ?_
      exact_mod_cast Nat.pow_sub_le_descFactorial F t
    have hlog := log_le_log (pow_pos hhalf t) hpow
    rw [log_pow, log_div hFp.ne' (by norm_num)] at hlog
    have hs := log_le_log (rpow_pos_of_pos hn _) hF
    rw [log_rpow hn] at hs
    have hletter : 499998 / 1000000 * log (n : ℝ) ≤ log (F : ℝ) - log 2 := by
      linarith only [hs, hL, Real.log_two_lt_d9]
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hletter (Nat.cast_nonneg _)).trans hlog
  · have hA := mul_le_mul_of_nonneg_right htp (show 0 ≤ log (n : ℝ) by linarith)
    linarith only [hA, hL, Real.log_three_lt_d9]

/-- At the tuple levels used here the falling factorial loses at most
a factor of two per letter. -/
theorem two_mul_le_of_level {n F t : ℕ}
    (hL : 1000000 ≤ log (n : ℝ))
    (ht : (t : ℝ) ≤ (n : ℝ) ^ (13 / 100 : ℝ))
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F : ℝ)) : 2 * t ≤ F := by
  have hn : 0 < (n : ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg n)
    rw [hz, log_zero] at hL
    norm_num at hL
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpow : 2 * (n : ℝ) ^ (13 / 100 : ℝ) ≤ (n : ℝ) ^ (499999 / 1000000 : ℝ) := by
    rw [← log_le_log_iff (mul_pos h2 (rpow_pos_of_pos hn _)) (rpow_pos_of_pos hn _),
      log_mul h2.ne' (rpow_pos_of_pos hn _).ne', log_rpow hn, log_rpow hn]
    linarith only [hL, Real.log_two_lt_d9]
  exact_mod_cast (mul_le_mul_of_nonneg_left ht h2.le).trans (hpow.trans hF)


/-- The entropy list bound (2824–2830) at level t, with an explicit large-n
threshold. The action may in particular be the diagonal permutation action. -/
theorem tuple_list {n t : ℕ} [MulAction G (Fin t ↪ Fin n)] {F : Finset (Fin n)}
    (hL : 1000000 ≤ log (n : ℝ)) (ht : 1 ≤ t)
    (htn : (t : ℝ) ≤ (n : ℝ) ^ (13 / 100 : ℝ))
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F.card : ℝ))
    {B : Finset G} (hsym : ∀ g ∈ B, g⁻¹ ∈ B) {μ : G → ℝ} (hμ : IsLaw μ)
    (htrace : fixedTrace (Fin t ↪ Fin n) (gram μ) ≤ 3/2)
    {a : ℝ} (hc : ∀ m : ℕ, m < 36 →
      1 - ((m:ℝ)+1)*a ≤ retained B (power μ (m+1)))
    (hp : 15 ≤ Pstar a)
    {D : ℝ} (hD : ∀ y, ((images (starts F t) B y).card : ℝ) ≤ exp D) :
    0.49999 * (1 - 1/Pstar a) * (t * log (n:ℝ)) ≤ D := by
  have htf := two_mul_le_of_level hL htn hF
  have hfn : F.card ≤ n := by simpa using card_le_univ F
  obtain ⟨ha,hb,hl⟩ := card_bounds hL ht htf hfn hF
  have hs : (starts F t).card = F.card.descFactorial t := WalkCard.card_tuples_in F t
  have : Nonempty (starts F t) := by
    apply Fintype.card_pos_iff.mp
    rw [Fintype.card_coe, hs]
    exact Nat.descFactorial_pos.mpr (by omega)
  refine action_list (starts F t) hsym hμ htrace hc hp ?_ ?_ hl hD
  · simpa only [Fintype.card_embedding_eq, Fintype.card_fin] using ha
  · rw [hs]; norm_num at hb ⊢; linarith

end Six.WalkThirtySix
