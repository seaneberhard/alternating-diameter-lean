import Reduction.ReadArrow
import Reduction.Tails

/-! Section 10. Sum over the union of the arrow endpoints. We first
allow arbitrary lists. Injectivity can only decrease the total. -/
noncomputable section
open Real Finset
namespace Babai.Alt.Reading

variable {n q h : ℕ} {w : ℝ}

private def touched (T : Equiv.Perm (Fin n)) (z : Fin h → Fin n) : Finset (Fin n) :=
  univ.image z ∪ univ.image (T ∘ z)

private lemma touched_cons (T : Equiv.Perm (Fin n)) (D : Finset (Fin n))
    (x : Fin n) (z : Fin h → Fin n) :
    D ∪ touched T (Fin.cons x z) = insert x (insert (T x) D) ∪ touched T z := by
  ext y
  simp only [touched,mem_union,mem_insert,mem_image,mem_univ,true_and,Fin.exists_fin_succ,
    Fin.cons_zero,Fin.cons_succ,Function.comp_apply]
  grind

/-- D contains the endpoints exposed so far. Each remaining arrow
needs room for at most two additional endpoints. -/
private lemma sum_lists (T : Equiv.Perm (Fin n)) (q : ℕ)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hfix : w * ((univ.filter (fun x => T x = x)).card : ℝ) ≤ 1)
    (hn : w^2 * (n : ℝ) ≤ 1)
    (h : ℕ) (D : Finset (Fin n)) (room : D.card + 2*h ≤ 4*q) :
    (∑ z : Fin h → Fin n, w ^ (D ∪ touched T z).card) ≤
      w^D.card * (8*(q:ℝ)+2)^h := by
  induction h generalizing D with
  | zero =>
    have empty (z : Fin 0 → Fin n) : touched T z = ∅ := by
      ext i
      simp [touched]
    simp only [empty,union_empty,Fintype.sum_unique,pow_zero,mul_one,le_refl]
  | succ h ih =>
    let U (x : Fin n) := insert x (insert (T x) D)
    have step : (∑ x, w ^ (U x).card) ≤ w^D.card * (8*(q:ℝ)+2) := by
      have split (x : Fin n) : w ^ (U x).card = w^D.card * w^((U x).card-D.card) := by
        have sub : D ⊆ U x := by
          intro y hy
          exact mem_insert_of_mem (mem_insert_of_mem hy)
        rw [← pow_add,Nat.add_sub_of_le (card_le_card sub)]
      simp_rw [split]
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((arrow_step T D hw hw1 hfix hn).trans ?_) (pow_nonneg hw _)
      have dc : (D.card:ℝ) ≤ 4*q := by exact_mod_cast (show D.card ≤ 4*q by omega)
      linarith only [dc]
    rw [Tails.sum_cons]
    calc
      _ ≤ ∑ x, w^(U x).card * (8*(q:ℝ)+2)^h := by
        refine sum_le_sum fun x _ => ?_
        simp_rw [touched_cons]
        refine ih (U x) ?_
        have a := card_insert_le (T x) D
        have b := card_insert_le x (insert (T x) D)
        unfold U
        omega
      _ ≤ _ := by
        rw [← sum_mul,pow_succ' (8*(q:ℝ)+2),← mul_assoc]
        exact mul_le_mul_of_nonneg_right step (by positivity)

/-- The set of labels occurring in the two tuples z and Tz. -/
def arrowLabels (T : Equiv.Perm (Fin n)) (z : Tuples n q) : Finset (Fin n) :=
  univ.image z ∪ univ.image (T • z)

lemma arrowLabels_card (T : Equiv.Perm (Fin n)) (z : Tuples n q) :
    q ≤ (arrowLabels T z).card ∧ (arrowLabels T z).card ≤ 2*q := by
  have size (y : Tuples n q) : (univ.image y).card = q := by
    rw [card_image_of_injective _ y.injective,card_univ,Fintype.card_fin]
  constructor
  · exact (size z).ge.trans (card_le_card subset_union_left)
  · unfold arrowLabels
    refine (card_union_le _ _).trans ?_
    rw [size,size,two_mul]

lemma arrow_pair_card (T : Equiv.Perm (Fin n)) (z z' : Tuples n q) :
    q ≤ (arrowLabels T z ∪ arrowLabels T z').card ∧
      (arrowLabels T z ∪ arrowLabels T z').card ≤ 4*q := by
  have a := arrowLabels_card T z
  have b := arrowLabels_card T z'
  exact ⟨a.1.trans (card_le_card subset_union_left),(card_union_le _ _).trans (by omega)⟩

private lemma sum_tuples (T : Equiv.Perm (Fin n)) (q : ℕ)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hfix : w * ((univ.filter (fun x => T x = x)).card : ℝ) ≤ 1)
    (hn : w^2 * (n : ℝ) ≤ 1) (D : Finset (Fin n)) (room : D.card ≤ 2*q) :
    (∑ z : Tuples n q, w ^ (D ∪ arrowLabels T z).card) ≤
      w^D.card * (8*(q:ℝ)+2)^q := by
  have a := sum_lists T q hw hw1 hfix hn q D (by omega)
  exact (Tails.sum_embedded (f:=fun z : Fin q → Fin n => w^(D ∪ touched T z).card)
    (fun _ => pow_nonneg hw _)).trans a

theorem arrows (T : Equiv.Perm (Fin n)) (q : ℕ)
    (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hfix : w * ((univ.filter (fun x => T x = x)).card : ℝ) ≤ 1)
    (hn : w^2 * (n : ℝ) ≤ 1) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q, w^(arrowLabels T z ∪ arrowLabels T z').card) ≤
      (8*(q:ℝ)+2)^(2*q) := by
  have a := sum_tuples T q hw hw1 hfix hn ∅ (by simp)
  simp only [empty_union,card_empty,pow_zero,one_mul] at a
  refine (sum_le_sum (fun z _ =>
    sum_tuples T q hw hw1 hfix hn (arrowLabels T z) (arrowLabels_card T z).2)).trans ?_
  rw [← sum_mul,two_mul q,pow_add]
  exact mul_le_mul_of_nonneg_right a (by positivity)

/-- The n^(-.99h) sum in the uniform comparison, with h counting distinct
labels across z, Tz, z' and Tz'. -/
theorem weighted_arrows (T : Equiv.Perm (Fin n)) (q : ℕ) (hn : 1 ≤ n)
    (hfix : ((univ.filter (fun x => T x = x)).card : ℝ) ≤ (n:ℝ)^(99/100:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      (n:ℝ)^(-(99/100:ℝ)*((arrowLabels T z ∪ arrowLabels T z').card:ℝ))) ≤
      (8*(q:ℝ)+2)^(2*q) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  simp_rw [rpow_mul_natCast np.le]
  refine arrows T q (by positivity) ?_ ?_ ?_
  · exact (rpow_le_rpow_of_exponent_le one (by norm_num : -(99/100:ℝ) ≤ 0)).trans_eq
      (rpow_zero _)
  · refine (mul_le_mul_of_nonneg_left hfix (by positivity)).trans ?_
    rw [← rpow_add np,neg_add_cancel,rpow_zero]
  · rw [sq,← rpow_add np]
    calc
      _ = (n:ℝ)^(-(99/100:ℝ) + -(99/100:ℝ) + 1) := by
        rw [rpow_add np _ (1:ℝ),rpow_one]
      _ ≤ (n:ℝ)^(0:ℝ) := rpow_le_rpow_of_exponent_le one (by norm_num)
      _ = 1 := rpow_zero _

end Babai.Alt.Reading
end
