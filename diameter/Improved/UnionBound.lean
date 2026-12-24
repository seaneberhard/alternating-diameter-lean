import Improved.Incidence

/-!
# A two-letter estimate for taking neighbours
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


lemma cover_overlap (F : Rows n) (U : Finset (Fin n)) (x : Fin n) :
    ((F x ∩ cover F U).card:ℝ) ≤ ∑ y ∈ U, common F x y := by
  have eq : F x ∩ cover F U = U.biUnion fun y => F x ∩ F y := by
    ext z
    simp only [mem_inter,in_cover,mem_biUnion]
    aesop
  rw [eq]
  exact le_trans (Nat.cast_le.mpr card_biUnion_le) (by rw [Nat.cast_sum]; exact le_rfl)

lemma row_union (F : Rows n) (U : Finset (Fin n)) :
    ∑ x ∈ U, ((F x).card:ℝ) ≤ ((cover F U).card:ℝ)+
      ∑ x ∈ U, ∑ y ∈ U.erase x, common F x y := by
  induction U using Finset.induction_on with
  | empty => simp [cover]
  | @insert x U hx ih =>
    have e : cover F (insert x U) = F x ∪ cover F U := by
      simp only [cover,biUnion_insert]
    have c := Nat.cast_inj (R:=ℝ) |>.mpr (card_union_add_card_inter (F x) (cover F U))
    simp only [Nat.cast_add] at c
    have u : ∑ i ∈ U, ∑ y ∈ U.erase i, common F i y ≤
        ∑ i ∈ U, ∑ y ∈ (insert x U).erase i, common F i y := by
      apply sum_le_sum
      intro i _
      exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (subset_insert _ _))
        (fun y _ _ => common_nn F i y)
    rw [sum_insert hx,sum_insert hx,e,erase_insert hx]
    linarith only [c,ih,u,cover_overlap F U x]

lemma twoMean (h : Draw μ) (x : Fin n) (U : Finset (Fin n)) :
    (1-1/(n:ℝ))/n*U.card ≤ μ.prob (fun g => g.val x ∈ U) ∧
      μ.prob (fun g => g.val x ∈ U) ≤ (1+1/(n:ℝ))/n*U.card := by
  simpa only [cardBits,Babai.Law.prob] using
    h.pick x (fun y => bit (y ∈ U)) (fun _ => bit_pos _)

lemma pairMean (h : Draw μ) (xy : x ≠ y) (U V : Finset (Fin n)) :
    μ.prob (fun g => g.val x ∈ U ∧ g.val y ∈ V) ≤
      (1+4/(n:ℝ))/(n:ℝ)^2*(U.card*V.card) := by
  have e := h.twin xy (fun u v => bit (u ∈ U) * bit (v ∈ V))
    (fun _ _ => mul_nonneg (bit_pos _) (bit_pos _))
  simp only [←mul_sum,←sum_mul,cardBits] at e
  simpa only [Babai.Law.prob,bit_and] using e

lemma edgeMean (h : Draw μ) (xy : x ≠ y) (F : Rows n) :
    μ.prob (fun g => g.val y ∈ F (g.val x)) ≤ (1+4/(n:ℝ))/(n:ℝ)^2*total F := by
  simpa only [Babai.Law.prob,cardBits,total] using
    h.twin xy (fun u v => bit (v ∈ F u)) (fun _ _ => bit_pos _)

lemma commonMean (h : Draw μ) (cF : Caps F a) (xy : x ≠ y) :
    μ.mean (fun g => common (label g F) x y) ≤ 2*a^2/n := by
  simp only [common_label]
  have np := h.tall.pos
  have q : (4:ℝ) ≤ n := by linarith only [h.tall.huge]
  refine (h.twin xy (common F) (common_nn F)).trans ?_
  apply (mul_le_mul_of_nonneg_left cF.common_sum (by positivity :
    0 ≤ (1+4/(n:ℝ))/(n:ℝ)^2)).trans
  have c : 1+4/(n:ℝ) ≤ 2 := by rw [add_comm];linarith only [(div_le_one np).mpr q]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right c (sq_nonneg _))
    (by positivity : 0 ≤ (n:ℝ)*a^2)).trans_eq ?_
  field_simp

lemma spreadMean (h : Draw μ) (cF : Caps F a) (U : Finset (Fin n)) :
    U.card*((1-1/(n:ℝ))/n*total F) - (U.card:ℝ)^2*(2*a^2/n) ≤
      μ.mean (fun g => ((cover (label g F) U).card:ℝ)) := by
  have b := μ.mono (fun g _ => row_union (label g F) U)
  rw [μ.mean_add, μ.linear_sum U (fun x g => ((label g F x).card:ℝ)),
    μ.linear_sum U (fun x g => ∑ y ∈ U.erase x, common (label g F) x y)] at b
  have p : U.card*((1-1/(n:ℝ))/n*total F) ≤
      ∑ x ∈ U, μ.mean (fun g => ((label g F x).card:ℝ)) := by
    apply sum_real_lower
    intro x _
    simp only [label,pull_size]
    exact (h.pick x (fun z => ((F z).card:ℝ)) (fun z => Nat.cast_nonneg _)).1
  have q : ∑ x ∈ U, μ.mean (fun g => ∑ y ∈ U.erase x, common (label g F) x y) ≤
      (U.card:ℝ)^2*(2*a^2/n) := by
    rw [sq,mul_assoc]
    apply sum_real_upper
    intro x _
    rw [μ.linear_sum _ (fun y g => common (label g F) x y)]
    refine (sum_real_upper _ (fun y hy => commonMean h cF
      (Ne.symm (mem_erase.mp hy).1))).trans ?_
    gcongr
    exact erase_subset _ _
  linarith only [b,p,q]

end Diameter250.Initial.Duo
