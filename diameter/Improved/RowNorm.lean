import Improved.RowBound

/-!
# Projection estimates
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

open Function
variable {x : Tuples n q}

lemma restricted (a : Projects P (point x) w) (D : Finset (Fin q)) :
    ∑ z, |padded w z| ≤
      2 ^ D.card * ∑ z, restrictTo (univ.image x) D w z := by
  induction D using Finset.induction_on with
  | empty => simp [restrictTo]
  | @insert i D hi ih =>
    have h := sum_le_sum (s:=univ) (fun z _ => restrict_one a hi z)
    rw [←mul_sum,sum_updates,sum_updates,mul_left_comm] at h
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) (x i).isLt
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h hn) (by positivity))

lemma Projects.at_most_one (a : Projects P (point x) w) (y : Tuples n q) :
    |w y| ≤ 1 := by
  have h := (coord_sq w y).trans a.energy_le
  simp [energy,point] at h
  exact h

def rowCost (q : ℕ) : ℝ := 2^q * (q:ℝ)^q

lemma Projects.row_bound (a : Projects P (point x) w) :
    ∑ y, |w y| ≤ rowCost q := by
  let r := fun z => restrictTo (univ.image x) univ w z
  have htotal : ∑ y, |w y| ≤ ∑ z, |padded w z| := by
    have h := sum_le_sum_of_subset_of_nonneg
      (s:=univ.image (showTuple (n:=n) (q:=q))) (t:=univ)
      (f:=fun z => |padded w z|) (subset_univ _) (fun _ _ _ => abs_nonneg _)
    rw [sum_image showTuple_inj.injOn] at h
    simpa only [showTuple,padded_at] using h
  have hbox : ∑ z, r z ≤ (q:ℝ)^q := by
    let onBox : (Fin q → Fin q) → Fin q → Fin n := fun g i => x (g i)
    have surj (z : Fin q → Fin n) (ok : ∀ i ∈ univ, z i ∈ univ.image x) :
        z ∈ univ.image onBox := by
      have hs (i) : ∃ b, x b = z i := (mem_image.mp (ok i (mem_univ _))).imp
        fun _ a => a.2
      choose g hg using hs
      exact mem_image.mpr ⟨g,mem_univ _,funext hg⟩
    calc
      _ = ∑ z ∈ univ.image onBox, r z := by
        symm
        apply sum_subset (subset_univ _)
        intro z _ h
        exact ite_eq_right (fun ok => h (surj z ok))
      _ ≤ ∑ _z ∈ univ.image onBox, (1:ℝ) := by
        apply sum_le_sum
        intro z _
        unfold r restrictTo
        split
        · by_cases h : Injective z
          · change |padded w (⟨z,h⟩ : Tuples n q)| ≤ 1
            rw [padded_at];exact a.at_most_one _
          rw [padded_bad _ _ h,abs_zero];norm_num
        exact zero_le_one
      _ ≤ (q:ℝ)^q := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (card_image_le.trans_eq (by simp :
          (univ : Finset (Fin q → Fin q)).card = q^q))
  have z := restricted a univ
  rw [card_univ,Fintype.card_fin] at z
  exact htotal.trans (z.trans (mul_le_mul_of_nonneg_left hbox (by positivity)))

lemma Projects.sup_bound (a : Projects P u w) {M : ℝ} (h : ∀ y, |u y| ≤ M)
    (hM : 0 ≤ M) (x : Tuples n q) : |w x| ≤ rowCost q * M := by
  obtain ⟨v,b⟩ := projects P (point x)
  rw [b.reproduce a]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b:= (∑ y, |v y|) * M) ?_ (mul_le_mul_of_nonneg_right b.row_bound hM)
  rw [sum_mul]
  exact sum_le_sum (fun y _ => by
    rw [abs_mul,mul_comm];exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))

lemma Projects.sum_bound (a : Projects P u w) : ∑ y, |w y| ≤ rowCost q * ∑ y, |u y| := by
  choose r h using (fun x : Tuples n q => projects P (point x))
  have sym (x y) : r x y = r y x := by
    rw [←(h y).entry (h x).sub,pairing_symm,(h x).entry (h y).sub]
  calc
    _ ≤ ∑ x, ∑ y, |r y x| * |u y| := by
      apply sum_le_sum
      intro x _
      rw [(h x).reproduce a]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum (fun y _ => by rw [abs_mul,sym y x,mul_comm])
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun y _ => by
        rw [←sum_mul];exact mul_le_mul_of_nonneg_right (h y).row_bound (abs_nonneg _)

end Diameter250.Split
