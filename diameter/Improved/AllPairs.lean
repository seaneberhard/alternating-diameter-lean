import Improved.SmallLists

/-!
# Simultaneous tests on all ordered pairs
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


variable {Ω : Type} {E : Finset Ω}

lemma sample_all (ν : Babai.Law E) (P : Fin n → Fin n → Ω → Prop)
    (bad : ∀ x y, x ≠ y → ν.prob (fun v => ¬P x y v) ≤ p)
    (cost : (n:ℝ)^2*p^m < 1) :
    ∃ v ∈ pool E m, ∀ x y : Fin n, x ≠ y → ∃ i, P x y (v i) := by
  let fail := fun v : Fin m → Ω => ∃ x y : Fin n, x ≠ y ∧ ∀ i, ¬ P x y (v i)
  let Q := fun z : Fin n × Fin n => fun v : Fin m → Ω => ∀ i, ¬ P z.1 z.2 (v i)
  let D := univ.filter fun z : Fin n × Fin n => z.1 ≠ z.2
  have e : (ν.iid m).prob fail ≤ D.card*p^m := by
    apply (ν.iid m).union_bound D Q
    · rintro v _ ⟨x,y,xy,f⟩
      exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,xy⟩,f⟩
    intro z hz
    unfold Q
    rw [ν.iid_prob (fun _ w => ¬ P z.1 z.2 w),prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (ν.prob_nonneg _) (bad _ _ (mem_filter.mp hz).2) _
  by_cases pn : 0 ≤ p
  · have u : (D.card:ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast (show D.card ≤ n^2 by simpa [sq] using card_le_univ D)
    by_contra! h
    have t : 1 ≤ (ν.iid m).prob fail := by
      apply (ν.iid m).lower
      intro v hv
      exact (bit_yes (show fail v from h v hv)).ge
    exact cost.not_ge ((t.trans e).trans (mul_le_mul_of_nonneg_right u (pow_nonneg pn m)))
  obtain ⟨v,hv⟩ := (ν.iid m).nonempty
  exact ⟨v,hv,fun x y xy => False.elim (pn ((ν.prob_nonneg _).trans (bad _ _ xy)))⟩

lemma cover_cost (hn : Tall n) (p0 : 0 < p)
    (gain : (m:ℝ) * (-log p) ≥ 3*log (n:ℝ)) :
    (n:ℝ)^2*p^m < 1 := by
  have np := hn.pos
  apply (log_lt_log_iff (by positivity) (by norm_num : (0:ℝ)<1)).mp
  rw [log_mul (by positivity) (by positivity),log_one,log_pow,log_pow]
  push_cast
  linarith only [gain,hn.plus]

lemma root_sq (n : ℕ) : log (n:ℝ) ≤ (root n:ℝ)^2 :=
  Real.sqrt_le_iff.mp (show √(log (n:ℝ)) ≤ (root n:ℝ) from Nat.le_ceil _) |>.2

lemma fixed_cost (hn : Tall n) :
    (n:ℝ)^2*(1/2:ℝ)^(10*root n^2) < 1 := by
  apply cover_cost hn (by norm_num)
  rw [log_div one_ne_zero (by norm_num),log_one]
  push_cast
  linarith only [root_sq n,hn.plus,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (sq_nonneg (root n:ℝ))]

lemma fast_cost (hn : Tall n) :
    (n:ℝ)^2*((1/2:ℝ)^root n)^(10*root n) < 1 := by
  rw [← pow_mul,show root n*(10*root n) = 10*root n^2 by ring]
  exact fixed_cost hn

end Diameter250.Initial.Duo
