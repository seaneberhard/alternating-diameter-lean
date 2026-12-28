import Six.MomentCheapRow

/-!
# Two ordinary discrepancies in each short marked moment

For a fixed marked tuple R, both inverse prescriptions become forward
queries on R. Each ordinary law comparison then costs one factor of ε.
This supplies the square of the weaker precision at paper line 1219.
-/
noncomputable section
open Finset Babai Babai.Alt Six.MomentMarkers Six.MomentCheapRow
open scoped Classical
namespace Six.MomentPair

variable {n p i j k q h b : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {u : Tuples n q → ℝ}

private def weighted (d : A n → ℝ) (R : Tuples n p) (L : Tuples n p → Prop) (v : A n) :=
  d v * bit (L (v • R))

private lemma wp (ν : Law C) (R : Tuples n p) (L : Tuples n p → Prop) (v : A n) :
    0 ≤ weighted ν.weight R L v := mul_nonneg (ν.weight_nonneg _) (bit_pos _)

private lemma entry (l : Laws μ ν k) (R : Tuples n p) (L : Tuples n p → Prop)
    (z : Quad n q) (room : p+4*q ≤ k) :
    |∑ v, weighted (diff μ ν) R L v * fourth (moved u v) z| ≤
      eps n k * ∑ v, weighted ν.weight R L v * |fourth (moved u v) z| := by
  let U (x : Tuples n q × Tuples n q) := labels x.1 ∪ labels x.2
  have size (x : Tuples n q × Tuples n q) : (U x).card ≤ 2*q :=
    (card_union_le _ _).trans (by rw [lab,lab]; omega)
  let T := U z.1 ∪ U z.2
  have hd : (labels R ∪ T).card ≤ k := by
    refine (card_union_le _ _).trans ?_
    rw [lab]
    unfold T
    have := card_union_le (U z.1) (U z.2)
    have := size z.1
    have := size z.2
    omega
  have h := MomentCheapRow.compare l hd (f:=fun v =>
      bit (L (v • R)) * fourth (fun y => u (v • y)) z) (by
    intro v w e
    have e' : ∀ x ∈ T, v x = w x := fun x hx => e _ (mem_union_right _ hx)
    simp only [fourth,same _ R subset_union_left v w e,
      same _ z.1.1 (subset_union_left.trans subset_union_left) v w e',
      same _ z.1.2 (subset_union_right.trans subset_union_left) v w e',
      same _ z.2.1 (subset_union_left.trans subset_union_right) v w e',
      same _ z.2.2 (subset_union_right.trans subset_union_right) v w e'])
  simp only [mean_full,abs_mul,abs_of_nonneg (bit_pos _)] at h
  unfold weighted diff MomentCheapRow.moved
  simp only [mul_assoc,sub_mul,sum_sub_distrib]
  simpa only [fourth,abs_mul,mul_assoc] using! h

private theorem double (l : Laws μ ν k) (R : Tuples n p) (L M : Tuples n p → Prop)
    (room : p+4*q ≤ k) (norm : energy u ≤ 1) :
    |∑ w, weighted (diff μ ν) R M w * ∑ v, weighted (diff μ ν) R L v *
      pairing (moved u v) (moved u w)^4| ≤
    eps n k ^ 2 * ∑ w, weighted ν.weight R M w * ∑ v, weighted ν.weight R L v * 1 := by
  let F (v : A n) (z : Quad n q) := fourth (moved u v) z
  let d := weighted (diff μ ν) R
  let r := weighted ν.weight R
  have ep : 0 ≤ eps n k := by unfold eps; positivity
  have eq : (∑ w, d M w * ∑ v, d L v * pairing (moved u v) (moved u w)^4) =
      ∑ z, (∑ w, d M w * F w z) * (∑ v, d L v * F v z) := by
    simp only [pairing, ← gram_four,sum_mul]
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by unfold F; ring
  rw [eq]
  calc
    _ ≤ ∑ z, (eps n k * ∑ w, r M w * |F w z|) *
        (eps n k * ∑ v, r L v * |F v z|) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (entry l R M z room) (entry l R L z room) (abs_nonneg _)
        (mul_nonneg ep (sum_nonneg fun w _ => mul_nonneg (wp ν R M w) (abs_nonneg _)))
    _ = eps n k ^ 2 * ∑ w, r M w * ∑ v, r L v * ∑ z, |F v z| * |F w z| := by
      simp_rw [mul_mul_mul_comm (eps n k) _ (eps n k), sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun z _ => by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (wp ν R M w)) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (fourth_abs norm v w) (wp ν R L v)



private def accept (P : Tuples n (i+j)) (R : Tuples n (b+j)) (ρ : Tuples n j)
    (Y : Tuples n (b+j)) :=
  (cut b j Y).2 = (cut i j P).2 ∧ inside (cut b j Y).1 (labels (cut i j P).1)
    ∧ (cut b j R).2 = ρ

private lemma accepts (P : Tuples n (i+j)) (R : Tuples n (b+j)) (ρ : Tuples n j)
    (w : A n) :
    accept P R ρ (w • R) ↔
    w⁻¹ • (cut i j P).2 = ρ ∧ R ∈ choices (labels (X P w)) ρ b := by
  have aux (a : Fin n) :
      w.val a ∈ labels (cut i j P).1 ↔ a ∈ labels (X P w) := by
    simp only [labels,mem_map,mem_univ,true_and]
    exact exists_congr fun x => (eq_comm.trans w.val.eq_symm_apply.symm).trans eq_comm
  have test : inside (w • (cut b j R).1) (labels (cut i j P).1) ↔
      inside (cut b j R).1 (labels (X P w)) := forall_congr' fun t => aux _
  simp only [accept,cut_action,choices,mem_filter,mem_univ,true_and]
  change w • (cut b j R).2 = _ ∧ inside (w • (cut b j R).1) _ ∧ _ ↔ _
  rw [test]
  by_cases h : (cut b j R).2 = ρ
  · rw [h]
    exact and_congr (eq_inv_smul_iff.symm.trans eq_comm) Iff.rfl
  simp [h]

private def fix (P : Tuples n (i+j)) (ρ : Tuples n j) (d : A n → ℝ) :=
  Six.MomentMarkers.restrict (fun v : A n => v⁻¹ • (cut i j P).2) ρ d

private theorem separate (P : Tuples n (i+j)) (ρ : Tuples n j)
    (M : Finset (Fin i)) (d : A n → ℝ) (T : A n → A n → ℝ) :
    (∑ w, fix P ρ d w * ∑ v with M ⊆ shared (X P v) (X P w), fix P ρ d v * T w v) =
      slots n j ^ 2 * ∑ R : Tuples n (M.card+j),
        ∑ w, weighted d R (accept P R ρ) w *
          ∑ v, weighted d R (fun Y => Y = face (pick j M) P) v * T w v := by
  rw [sum_comm (f:=fun R w => weighted d R (accept P R ρ) w * _),mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have eq (R : Tuples n (M.card+j)) :
      (∑ v, weighted d R (fun Y => Y = face (pick j M) P) v * T w v) =
      ∑ v with v⁻¹ • face (pick j M) P = R, d v * T w v := by
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    have e : v⁻¹ • face (pick j M) P = R ↔ v • R = face (pick j M) P :=
      eq_comm.trans eq_inv_smul_iff
    by_cases t : v • R = face (pick j M) P <;> simp only [weighted,e,bit,t,↓reduceIte,
      mul_one,mul_zero,zero_mul]
  simp_rw [eq]
  unfold fix X
  rw [combine]
  have de : choices (labels (w⁻¹ • (cut i j P).1)) ρ M.card =
      univ.filter (fun R => R ∈ choices (labels (X P w)) ρ M.card) := by
    ext a
    exact (mem_filter.trans (and_iff_right (mem_univ _))).symm
  rw [de,sum_filter]
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun R _ => ?_
  by_cases hw : w⁻¹ • (cut i j P).2 = ρ <;>
    by_cases hr : R ∈ choices (labels (X P w)) ρ M.card <;>
    simp only [weighted,bit,accepts,Six.MomentMarkers.restrict,hw,hr,↓reduceIte,
      true_and,false_and,slots] <;> ring





private lemma total (l : Laws μ ν k) (P : Tuples n (i+j)) (ρ : Tuples n j) (room : j ≤ k) :
    (∑ w, fix P ρ ν.weight w) = 1 := by
  have jp := slots_pos (show j ≤ n by have := l.large; omega)
  calc
    _ = slots n j * ∑ w with w⁻¹ • (cut i j P).2 = ρ, ν.weight w * 1 := by
      rw [sum_filter,mul_sum]
      exact sum_congr rfl fun w _ => by
        by_cases t : w⁻¹ • (cut i j P).2 = ρ <;> simp [fix,Six.MomentMarkers.restrict,slots,t]
    _ = _ := by
      rw [prescribed]
      simp only [mul_one]
      rw [← Law.prob,MomentCheapRow.prob l _ _ room,mul_inv_cancel₀ jp.ne']

private lemma single (l : Laws μ ν k) (P : Tuples n (i+j)) (ρ : Tuples n j)
    (M : Finset (Fin i)) (room : M.card+j ≤ k) (w : A n) :
    (∑ v with M ⊆ shared (X P v) (X P w), fix P ρ ν.weight v * 1) ≤
      (2*(i:ℝ)/n)^M.card := by
  unfold fix X
  rw [combine,← mul_one ((2*(i:ℝ)/n)^M.card)]
  refine pack ρ _ (by have := l.large; omega) _ (by norm_num) fun R => ?_
  rw [prescribed]
  simp only [mul_one]
  rw [← Law.prob,MomentCheapRow.prob l _ _ room]

theorem low (l : Laws μ ν k) (P : Tuples n (i+j)) (ρ : Tuples n j)
    (M : Finset (Fin i)) (room : M.card+j+4*q ≤ k) (norm : energy u ≤ 1) :
    |∑ w, D P ρ μ ν w * ∑ v with M ⊆ shared (X P v) (X P w), D P ρ μ ν v *
      pairing (moved u v) (moved u w)^4| ≤ eps n k ^ 2 * (2*(i:ℝ)/n)^M.card := by
  have main : (∑ w, fix P ρ ν.weight w *
      ∑ v with M ⊆ shared (X P v) (X P w), fix P ρ ν.weight v * 1) ≤
      (2*(i:ℝ)/n)^M.card := by
    have nn (w) : 0 ≤ fix P ρ ν.weight w := by
      unfold fix Six.MomentMarkers.restrict
      split
      · exact mul_nonneg (by positivity) (ν.weight_nonneg _)
      exact le_rfl
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (single l P ρ M (by omega) w) (nn w)).trans ?_
    rw [← sum_mul,total l P ρ (by omega),one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left main (sq_nonneg _))
  change |∑ w, fix P ρ (diff μ ν) w * ∑ v with M ⊆ shared (X P v) (X P w),
    fix P ρ (diff μ ν) v * pairing (moved u v) (moved u w)^4| ≤ _
  rw [separate P ρ M (diff μ ν) (fun w v => pairing (moved u v) (moved u w)^4),
    separate P ρ M ν.weight (fun _ _ => 1), abs_mul,abs_of_nonneg (sq_nonneg _),
    mul_left_comm (eps n k ^ 2)]
  conv_rhs => arg 2; rw [mul_sum]
  exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun R _ => double l R _ _ room norm)) (sq_nonneg _)

#print axioms low
end Six.MomentPair
end
