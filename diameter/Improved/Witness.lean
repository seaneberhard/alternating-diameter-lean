import Improved.RowProduct

/-!
# Testing an ordered pair with a trusted row index
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


def witness (F J : Rows n) (Y : Finset (Fin n)) (y z : Fin n) :=
  (col F y ∩ Y) \ col J z

def outside (F : Rows n) (Y : Finset (Fin n)) (y : Fin n) :=
  Yᶜ.filter fun x => y ∈ F x

@[simp] lemma in_witness : x ∈ witness F J Y y z ↔ y ∈ F x ∧ x ∈ Y ∧ z ∉ J x := by
  simp [witness,and_assoc]

lemma witness_cap (cf : Caps F a) (J : Rows n) (Y : Finset (Fin n)) (y z : Fin n) :
    ((witness F J Y y z).card:ℝ) ≤ a :=
  (Nat.cast_le.mpr (card_le_card (show witness F J Y y z ⊆ col F y from
    sdiff_subset.trans inter_subset_left))).trans (cf.inn _)

lemma witness_count (sub : F ≤ J) (Y : Finset (Fin n)) (y z : Fin n) :
    ((col F y).card:ℝ) ≤ ((witness F J Y y z).card:ℝ) + common (col J) y z +
      ((outside F Y y).card:ℝ) := by
  have s : col F y ⊆ (witness F J Y y z ∪ (col J y ∩ col J z)) ∪ outside F Y y := by
    intro x hx
    have u := in_col.mp hx
    by_cases xy : x ∈ Y
    · apply mem_union_left
      by_cases v : z ∈ J x
      · exact mem_union_right _ (mem_inter.mpr ⟨in_col.mpr (sub _ u),in_col.mpr v⟩)
      exact mem_union_left _ (in_witness.mpr ⟨u,xy,v⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr xy,u⟩)
  unfold common
  exact_mod_cast (((card_le_card s).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma edge_max (h : Draw μ) (cf : Caps F a) (ha : 0 ≤ a) (simple : Loopless F)
    (x y : Fin n) : μ.prob (fun g => y ∈ label g F x) ≤ 2*a/n := by
  have np := h.tall.pos
  by_cases e : x = y
  · subst y
    exact (μ.cap _ 0 (fun g _ => (bit_no (mt in_label.mp (simple (g.val x)))).le)).trans
      (by positivity)
  simp only [in_label]
  apply (edgeMean h e F).trans
  have b : 1+4/(n:ℝ) ≤ 2 := by
    linarith only [(div_le_one np).mpr (show (4:ℝ) ≤ n by linarith only [h.tall.huge])]
  apply (mul_le_mul (div_le_div_of_nonneg_right b (sq_nonneg _)) cf.total_max
    (show 0 ≤ total F from sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp)

lemma little_outside (h : Draw μ) (cf : Caps F a) (ha : 0 ≤ a) (simple : Loopless F)
    (hy : (99/100:ℝ)*n ≤ Y.card) (y : Fin n) :
    μ.mean (fun g => ((outside (label g F) Y y).card:ℝ)) ≤ a/50 := by
  have np := h.tall.pos
  unfold outside
  rw [μ.mean_count _ (fun x g => y ∈ label g F x)]
  have c : (Yᶜ.card:ℝ) ≤ n/100 := by
    have p : (Yᶜ.card:ℝ)+Y.card = n := by exact_mod_cast (by simp : Yᶜ.card+Y.card = n)
    linarith only [hy,p]
  apply (sum_real_upper _ (fun x _ => edge_max h cf ha simple x y)).trans
  exact (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq (by field_simp; ring)

end Diameter250.Initial.Duo
