import Faster.Fixed

/-! Estimate the letters left outside an orbit after one further conjugate. -/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.OrbitStep
open Classical Babai.Alt.Nest Babai.Alt.Paths

variable {n a d b : ℕ} {q : ℝ} {B : Finset (A n)} {μ : Babai.Law B}
    {C : Finset (Fin n)} {g : A n}

lemma loss_point (t : Size n q) (u : Kernel μ univ q) (g : A n)
    (C : Finset (Fin n)) (x : Fin n) :
    μ.prob (fun v => (back v g).val x ∈ C) ≤
      2 * ((fixed g).card / (n:ℝ) + C.card / (n:ℝ)) := by
  have stay : μ.prob (fun v => v.val x ∈ fixed g) ≤ (fixed g).card * (2 / (n:ℝ)) := by
    apply μ.union_bound (fixed g) (fun y v => v.val x = y) (fun v _ h => ⟨_,h,rfl⟩)
    intro y _
    have h := u.upper x (mem_univ _) y
    rw [card_univ,Fintype.card_fin] at h
    exact h.trans (div_le_div_of_nonneg_right (by linarith only [t.small 14]) t.large.pos.le)
  have move : μ.prob (fun v => (back v g).val x ∈ C ∧ (back v g).val x ≠ x) ≤
      C.card * (2 / (n:ℝ)) := by
    apply μ.union_bound C (fun y v => (back v g).val x = y ∧ y ≠ x)
      (fun v _ h => ⟨_,h.1,rfl,h.2⟩)
    intro y _
    by_cases xy : x = y
    · rw [μ.zero_prob (fun _ _ h => h.2 xy.symm)]
      positivity
    have h := u.other t (mem_univ x) (mem_univ y) xy g
    rw [card_univ,Fintype.card_fin] at h
    exact (μ.prob_mono (fun _ _ e => e.1)).trans h
  refine (μ.split_le ?_).trans ((add_le_add stay move).trans_eq (by ring))
  intro v _ h
  by_cases e : (back v g).val x = x
  · exact Or.inl (back_fixed.mp (mem_fixed.mpr e))
  exact Or.inr ⟨h,e⟩

theorem loss_mean (t : Size n q) (u : Kernel μ univ q) (g : A n)
    (C : Finset (Fin n)) :
    μ.mean (fun v => ((intersect C C (back v g)).card:ℝ)) ≤
      2 * C.card * ((fixed g).card / (n:ℝ) + C.card / (n:ℝ)) := by
  unfold intersect
  rw [μ.mean_count C (fun x v => (back v g).val x ∈ C)]
  refine le_trans (b := C.card * (2 * ((fixed g).card / (n:ℝ) + C.card / (n:ℝ)))) ?_ ?_
  · rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun x _ => loss_point t u g C x)
  exact le_of_eq (by ring)

theorem loss_tail (t : Size n q) (u : Kernel μ univ q) (g : A n)
    (C : Finset (Fin n)) :
    μ.prob (fun v => 200 * C.card * ((fixed g).card / (n:ℝ) + C.card / (n:ℝ)) <
      ((intersect C C (back v g)).card:ℝ)) ≤ 1/100 := by
  by_cases hC : C = ∅
  · subst C
    rw [μ.zero_prob (fun v _ h => by simp [intersect] at h)]
    norm_num
  have cp : 0 < (C.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hC))
  have np := t.large.pos
  let A₀ : ℝ := 200 * C.card * ((fixed g).card / (n:ℝ) + C.card / (n:ℝ))
  have p : 0 < A₀ := by unfold A₀; positivity
  apply le_of_mul_le_mul_left _ p
  refine (μ.markov (f := fun v => ((intersect C C (back v g)).card:ℝ))
    (fun _ _ => by positivity) (fun _ _ h => le_of_lt h)).trans ((loss_mean t u g C).trans_eq ?_)
  unfold A₀
  ring

theorem loss_power (t : Size n q) (u : Kernel μ univ q)
    (hf : ((fixed g).card:ℝ) * q^a ≤ (n:ℝ))
    (hc : (C.card:ℝ) * q^d ≤ (n:ℝ)) (hb : b+1 ≤ d + min d a) :
    μ.prob (fun v => ¬ ((intersect C C (back v g)).card:ℝ) * q^b ≤ (n:ℝ)) ≤ 1/100 := by
  have qp := t.pos
  have np := t.large.pos
  have small : ((fixed g).card / (n:ℝ) + C.card / (n:ℝ)) * q^(min d a) ≤ 2 := by
    have f := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t.one (min_le_right d a))
      (Nat.cast_nonneg (α:=ℝ) (fixed g).card)).trans hf
    have c := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t.one (min_le_left d a))
      (Nat.cast_nonneg (α:=ℝ) C.card)).trans hc
    rw [← add_div,div_mul_eq_mul_div,div_le_iff₀ np]
    linarith only [f,c]
  have step : 400 * q^b ≤ q^(d + min d a) :=
    (mul_le_mul_of_nonneg_right (by norm_num : (400:ℝ) ≤ 10^8) (pow_nonneg qp.le b)).trans
      (t.step hb)
  refine (μ.prob_mono ?_).trans (loss_tail t u g C)
  intro v _ bad
  by_contra! h
  apply bad
  apply le_of_mul_le_mul_right _ (pow_pos qp (d + min d a))
  calc
    _ ≤ 200 * C.card * ((fixed g).card / (n:ℝ) + C.card / (n:ℝ)) * q^b * q^(d + min d a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = 200 * q^b * (C.card * q^d) * (((fixed g).card / (n:ℝ) + C.card / (n:ℝ)) *
        q^(min d a)) := by rw [pow_add]; ring
    _ ≤ 200 * q^b * n * 2 := by gcongr
    _ = (n:ℝ) * (400 * q^b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left step np.le


end Diameter250.Faster.Independent.OrbitStep
