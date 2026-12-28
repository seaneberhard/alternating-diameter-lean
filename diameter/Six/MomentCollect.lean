import Six.MomentRates

/-!
# Collecting short and long marked moments at weaker accuracy

Paper lines 1229–1243. Expand the exact kernel only after isolating
the error in the mask probabilities. The signed sum over both rows
in the short range uses the two independent discrepancies.
-/

noncomputable section
open Finset Real Six.MomentMarkers Six.MomentCheapRow Six.MomentRates
open scoped Classical
namespace Six.MomentCollect
variable {n f i k h q : ℕ} {Ω T Y : Type} [Fintype Ω] [Fintype Y]

private lemma exchange (hf : f ≤ n) (hi : 2*i ≤ n) (S : Ω → Finset (Fin i)) (a : Ω → ℝ) :
    (∑ v, a v * kernel n f i (S v).card) =
      ∑ M : Finset (Fin i), coeff n f i M.card * ∑ v with M ⊆ S v, a v := by
  calc
    _ = ∑ v, ∑ M : Finset (Fin i), if M ⊆ S v then coeff n f i M.card * a v else 0 := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, expansion hf hi, mul_comm, sum_mul]
      have e : (S v).powerset = univ.filter (fun M => M ⊆ S v) := by ext; simp
      rw [e]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun M _ => by rw [← sum_filter, mul_sum]



private theorem collect (s : MomentRates.Scale n f i k h q)
    (d : Ω → ℝ) (a : Ω → Ω → ℝ) (S : Ω → Ω → Finset (Fin i))
    (bound : ∀ M : Finset (Fin i), ((n:ℝ)/f)^M.card *
      |∑ w, d w * ∑ v with M ⊆ S w v, a w v| ≤ 9 * price n k q) :
    (∑ w, d w * ∑ v, a w v * kernel n f i (S w v).card) ≤
      2^i * ((((f:ℝ)/n)^i)^2 * (9 * price n k q)) := by
  have hi : 2*i ≤ n := by have := s.room; have := s.i_le; omega
  have card : ((univ : Finset (Finset (Fin i))).card : ℝ) = 2^i := by
    rw [card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [exchange s.fit hi,mul_sum]
  rw [sum_comm,← card,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun M _ => ?_
  simp_rw [mul_left_comm (d _) (coeff _ _ _ _),← mul_sum]
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (coeff_nonneg _ _ _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (coeff_scaled s.fit s.fpos hi M)
    (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound M) (sq_nonneg _)

private lemma weight (s : MomentRates.Scale n f i k h q)
    (d : Ω → ℝ) (a : Ω → Ω → ℝ) (S : Ω → Ω → Finset (Fin i))
    (mass : (∑ w, |d w|) ≤ 3) (rows : ∀ w, Absolute n h q (S w) (a w))
    (M : Finset (Fin i)) {t : ℝ} (cond : t = eps n k ∨ (t = 1 ∧ h < M.card+4*q)) :
    ((n:ℝ)/f)^M.card * (∑ w, |d w| * ∑ v with M ⊆ S w v, t * |a w v|) ≤
      9 * price n k q := by
  rw [mul_sum]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right mass
    (by unfold price; positivity : 0 ≤ 3 * price n k q)) (le_of_eq (by ring)))
  rw [sum_mul]
  refine sum_le_sum fun w _ => ?_
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (s.absolute_price (rows w) M cond) (abs_nonneg _)

private theorem aggregate (s : MomentRates.Scale n f i k h q)
    (d : Ω → ℝ) (a J : Ω → Ω → ℝ) (S : Ω → Ω → Finset (Fin i))
    (mass : (∑ w, |d w|) ≤ 3) (rows : ∀ w, Absolute n h q (S w) (a w))
    (low : ∀ M : Finset (Fin i), M.card+4*q ≤ h →
      |∑ w, d w * ∑ v with M ⊆ S w v, a w v| ≤ eps n k ^ 2 * (2*(i:ℝ)/n)^M.card)
    (mix : ∀ w v, |J w v - kernel n f i (S w v).card| ≤
        eps n k * kernel n f i (S w v).card) :
    (∑ w, d w * ∑ v, a w v * J w v) ≤
      (((f:ℝ)/n)^i)^2 * (n:ℝ)^(-2*(q:ℝ)-0.0003*(k:ℝ)) := by
  have ep : 0 ≤ eps n k := by unfold eps; positivity
  have tp : 0 ≤ price n k q := by unfold price; positivity
  have sign := collect s d a S (by
    intro M
    rcases le_or_gt (M.card+4*q) h with small|high
    · refine (mul_le_mul_of_nonneg_left (low M small)
        (by positivity : 0 ≤ ((n:ℝ)/f)^M.card)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul ((s.eps_sq).trans
        (le_mul_of_one_le_left tp (by norm_num : (1:ℝ) ≤ 9))) (s.ratio M.card)
        (by positivity) (by positivity) |>.trans_eq (mul_one _)
    have ht := weight s d a S mass rows M (t:=1) (Or.inr ⟨rfl,high⟩)
    simp only [one_mul] at ht
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _))
  have err := collect s (fun w => |d w|) (fun w v => eps n k * |a w v|) S (by
    intro M
    rw [abs_of_nonneg (sum_nonneg fun w _ => mul_nonneg (abs_nonneg _)
        (sum_nonneg fun v _ => mul_nonneg ep (abs_nonneg _)))]
    exact weight s d a S mass rows M (Or.inl rfl))
  refine le_trans ?_ ((add_le_add sign err).trans ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have t := mul_le_mul_of_nonneg_left (mix w v) (abs_nonneg (d w * a w v))
    rw [← abs_mul] at t
    have r := (le_abs_self _).trans t
    rw [abs_mul] at r
    linarith only [r]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left s.absorb (sq_nonneg _))
    nlinarith only [show 0 ≤ (2:ℝ)^i * ((((f:ℝ)/n)^i)^2 * price n k q) by positivity]



theorem restricted (s : MomentRates.Scale n f i k h q)
    (E : Finset T) (p : T → ℝ) (H : T → Ω → ℝ)
    (d : Ω → ℝ) (u : Ω → Y → ℝ) (shared : Ω → Ω → Finset (Fin i))
    (mass : (∑ v, |d v|) ≤ 3)
    (mix : ∀ v w, |joint E p H v w - kernel n f i (shared v w).card| ≤
      eps n k * kernel n f i (shared v w).card)
    (rows : ∀ w, Absolute n h q (fun v => shared v w)
       (fun v => d v * (∑ x, u v x * u w x)^4))
    (low : ∀ M : Finset (Fin i), M.card+4*q ≤ h →
      |∑ w, d w * ∑ v with M ⊆ shared v w, d v * (∑ x, u v x * u w x)^4| ≤
        eps n k ^ 2 * (2*(i:ℝ)/n)^M.card) :
    (∑ t ∈ E, p t * ∑ z, delta (fun v => d v * H t v) u z ^ 2) ≤
      (((f:ℝ)/n)^i)^2 * (n:ℝ)^(-2*(q:ℝ)-0.0003*(k:ℝ)) := by
  rw [delta_expansion]
  exact aggregate s d (fun w v => d v * (∑ x, u v x * u w x)^4)
    (fun w v => joint E p H v w) (fun w v => shared v w) mass rows low
    (fun w v => mix v w)

omit [Fintype Y] in
private theorem undo {j : ℕ} (r : Ω → Second n j) (ρ : Second n j)
    (d : Ω → ℝ) (u : Ω → Y → ℝ) (H : Ω → ℝ) (z : (Y × Y) × (Y × Y)) :
    delta (fun v => restrict r ρ d v * H v) u z =
      (n.descFactorial j : ℝ) * delta (fun v => if r v = ρ then d v * H v else 0) u z := by
  unfold delta
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : r v = ρ <;> simp [MomentMarkers.restrict,hv,mul_assoc]

theorem markers {j : ℕ} (F : Finset (Fin n)) (s : MomentRates.Scale n F.card i k h q)
    (hj : h+j = k)
    (E : Finset T) (p : T → ℝ) (V : T → Equiv.Perm (Fin n))
    (x : Ω → Fin i ↪ Fin n) (r : Ω → Second n j) (d : Ω → ℝ) (u : Ω → Y → ℝ)
    (mix : Soft k i E p V)
    (mass : ∀ ρ, (∑ v, |restrict r ρ d v|) ≤ 3)
    (rows : ∀ ρ w, Absolute n h q (fun v => shared (x v) (x w))
       (fun v => restrict r ρ d v * (∑ z, u v z * u w z)^4))
    (low : ∀ ρ, ∀ M : Finset (Fin i), M.card+4*q ≤ h →
      |∑ w, restrict r ρ d w * ∑ v with M ⊆ shared (x v) (x w),
        restrict r ρ d v * (∑ z, u v z * u w z)^4| ≤ eps n k ^ 2 * (2*(i:ℝ)/n)^M.card) :
    ((∑ ρ : Second n j, ∑ t ∈ E, p t * ∑ z,
      delta (fun v => if r v = ρ then d v * hit F (labels (x v)) (V t) else 0) u z ^ 2)
        / (n.descFactorial j : ℝ)) ≤
      (((F.card:ℝ)/n)^i / n.descFactorial j)^2 * (n:ℝ)^(-2*(q:ℝ)-0.0003*(k:ℝ)) := by
  have hn : 0 < (n.descFactorial j : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by have := s.room; omega))
  rw [div_le_iff₀ hn]
  have size : Fintype.card (Second n j) = n.descFactorial j := by
    unfold Second
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  rw [mul_comm, ← size, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun ρ _ => ?_
  rw [card_univ, size, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  have est := restricted s E p (fun t v => hit F (labels (x v)) (V t))
    (restrict r ρ d) u (fun v w => shared (x v) (x w))
      (mass ρ) (mix.joint_kernel F x) (rows ρ) (low ρ)
  refine le_trans ?_ est
  apply le_of_eq
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [undo r ρ d u (fun v => hit F (labels (x v)) (V t)), mul_pow]

#print axioms markers
end Six.MomentCollect
end
