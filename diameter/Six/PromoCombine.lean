import Six.PromoBad
import Six.PromoReindex

/-! Simultaneous lower bound after discarding failed tests, paper.tex
3023–3028 and 3050–3076. -/

noncomputable section
namespace Six.PromoCombine
open Finset Real PromoMass PromoBudget PromoHistories PromoTrials PromoMoment PromoReindex
open PromoAverage PromoRecovery CyclePredict PromoRetention
open scoped Classical

variable {n s t w h m d D : ℕ} {X : Type} [Fintype X]
  {u : Equiv.Perm (Fin n)} (P : Setup u d X D s t w h m)
  (f : Aux (colour u d) (Fin D) X t w m → ℝ)

abbrev Pred (_P : Setup u d X D s t w h m) := Aux (colour u d) (Fin D) X t w m → Prop

def block (g : Fin t → Equiv.Perm (Fin n)) (x : Lists u d t w) :=
  ∑ v : Shifts t D, ∑ p : T P, ∑ q : T P,
    f (broad P ⟨g,x,1,1⟩ v, (p.1,p.2.1.val,p.2.2), (q.1,q.2.1.val,q.2.2))

abbrev count : ℝ :=
  (Fintype.card (Shifts t D):ℝ) * Fintype.card (T P) * Fintype.card (T P)

theorem rejects (g : Fin t → Equiv.Perm (Fin n)) (x : Lists u d t w) (good : Pred P)
    (hbad : ∀ y ∈ P.B, ∀ y' ∈ P.B,
      ((univ.filter fun z : Short t D m X => ¬ good
        (draw (fixed P ⟨g,x,y,y'⟩ z.1 z.2.1 z.2.2.1) z.2.2.2)).card : ℝ) ≤
      (10:ℝ)^(-100:ℤ) * Fintype.card (Short t D m X)) :
    block P (fun z => if ¬ good z then 1 else 0) g x ≤ (10:ℝ)^(-100:ℤ) * count P := by
  rw [block, per_block P (fun z => if ¬ good z then 1 else 0)]
  calc
    _ ≤ ∑ _ ∈ P.B, ∑ _ ∈ P.B, (10:ℝ)^(-100:ℤ) * Fintype.card (Short t D m X) := by
      refine sum_le_sum fun y hy => sum_le_sum fun y' hy' => ?_
      simpa only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
        hbad y hy y' hy'
    _ = _ := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,count, ← Nat.cast_mul,← Nat.cast_mul,
        block_card,Nat.cast_mul,Nat.cast_mul]
      ring

omit [Fintype X] in
lemma bounded (A B : ℝ) (z : Aux (colour u d) (Fin D) X t w m) :
    truth P A B z ≤ (colour u d).card := by
  unfold truth
  exact Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_coe _))

lemma preserve (A B : ℝ) (good : Pred P)
    (g : Fin t → Equiv.Perm (Fin n)) (x : Lists u d t w)
    (tr : (10:ℝ)^(-24:ℤ) * (colour u d).card * count P ≤ block P (truth P A B) g x)
    (bad : block P (fun z => if ¬ good z then 1 else 0) g x ≤ (10:ℝ)^(-100:ℤ) * count P) :
    (10:ℝ)^(-25:ℤ) * (colour u d).card * count P ≤
      block P (fun z => if good z then truth P A B z else 0) g x := by
  have hd : block P (truth P A B) g x ≤
      block P (fun z => if good z then truth P A B z else 0) g x +
      (colour u d).card * block P (fun z => if ¬ good z then 1 else 0) g x := by
    have e (z) : truth P A B z ≤ (if good z then truth P A B z else 0) +
        (colour u d).card * (if ¬ good z then 1 else 0) := by
      by_cases hz : good z
      · simp [hz]
      · simpa [hz] using bounded P A B z
    simp only [block,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => e _
  norm_num at tr bad hd ⊢
  linarith only [tr,hd,mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg (α:=ℝ) (colour u d).card),
    show 0 ≤ ((colour u d).card:ℝ) * count P by unfold count; positivity]

theorem combine (A B : ℝ) (good : Pred P)
    (h : ∀ g ∈ WideSet P, ∃ S : Finset (Lists u d t w),
      0.00002 * Fintype.card (Lists u d t w) ≤ (S.card:ℝ) ∧
      ∀ x ∈ S, (10:ℝ)^(-25:ℤ) * (colour u d).card * count P ≤
        block P (fun z => if good z then truth P A B z else 0) g x) :
    (10:ℝ)^(-40:ℤ) * (colour u d).card * (draws P).card ≤
      ∑ z ∈ (draws P).filter good, truth P A B z := by
  let a := (10:ℝ)^(-25:ℤ) * (colour u d).card * count P
  let b := (10:ℝ)^(-40:ℤ) * (colour u d).card * count P
  have ha : 0 ≤ a := by unfold a count; positivity
  have hb : b ≤ 0.00002 * a := by
    unfold a b
    norm_num
    linarith only [show 0 ≤ ((colour u d).card:ℝ) * count P by unfold count; positivity]
  rw [sum_filter,reindex P]
  calc
    _ = ∑ _g ∈ WideSet P, Fintype.card (Lists u d t w) * b := by
      rw [sum_const,nsmul_eq_mul,PromoReindex.card]
      simp only [b,count,Nat.cast_mul]
      ring
    _ ≤ _ := by
      refine sum_le_sum fun g hg => ?_
      obtain ⟨S,hs,he⟩ := h g hg
      calc
        _ ≤ Fintype.card (Lists u d t w) * (0.00002 * a) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ S.card * a := by
          rw [← mul_assoc,mul_comm _ (0.00002:ℝ)]
          exact mul_le_mul_of_nonneg_right hs ha
        _ = ∑ _x ∈ S, a := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := (sum_le_sum he).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
            dsimp only; unfold truth; split <;> positivity))

#print axioms combine

end Six.PromoCombine
