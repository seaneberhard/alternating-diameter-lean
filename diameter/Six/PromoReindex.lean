import Six.PromoBudget

/-! Two ways of counting the auxiliary draws in paper.tex 3028–3040
and 3050–3076. One exposes the wide histories and then two independent
narrow tests. The other fixes both words before comparing all shifts. -/

noncomputable section
namespace Six.PromoReindex
open scoped Classical
open Finset CyclePredict PromoMass PromoTrials PromoAverage PromoHistories
open PromoRetention PromoMoment PromoCross

variable {n d D s t w h m : ℕ} {X : Type} {u : Equiv.Perm (Fin n)}
variable (P : Setup u d X D s t w h m)

abbrev WideSet := Fintype.piFinset (fun _ : Fin t => P.B)

abbrev T := Fin D × P.B × (Fin m → X)

private def regroup :
    Shifts t D × T P × T P ≃ P.B × P.B × Short t D m X where
  toFun
    | (v,(i,y,a),(j,y',b)) => (y,y',v,i,j,a,b)
  invFun
    | (y,y',v,i,j,a,b) => (v,(i,y,a),(j,y',b))
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X]

theorem block_card :
    Fintype.card (Shifts t D) * Fintype.card (T P) * Fintype.card (T P) =
      P.B.card * P.B.card * Fintype.card (Short t D m X) := by
  have he := Fintype.card_congr (regroup P)
  simpa only [Fintype.card_prod, Fintype.card_coe, mul_assoc] using he

theorem card :
    (draws P).card = (WideSet P).card * Fintype.card (Lists u d t w) *
      Fintype.card (Shifts t D) * Fintype.card (T P) * Fintype.card (T P) := by
  rw [draws, card_image_of_injective _ (PromoMass.injective P)]
  rw [tuples, card_product, card_product, card_product, card_univ, Fintype.card_prod]
  change ((WideSet P).card * (P.B.card * P.B.card)) *
    (Fintype.card (Lists u d t w) * Fintype.card (Short t D m X)) = _
  rw [mul_assoc (_ * _ * _), mul_assoc (_ * _), ← mul_assoc (Fintype.card (Shifts t D)),
    block_card]
  ring

variable (f : Aux (colour u d) (Fin D) X t w m → ℝ)

/-- Expose the two narrow words first, leaving the wide histories fixed. -/
theorem per_block (g : Fin t → Equiv.Perm (Fin n)) (x : Lists u d t w) :
    (∑ v : Shifts t D, ∑ p : T P, ∑ q : T P,
      f (broad P ⟨g,x,1,1⟩ v, (p.1,p.2.1.val,p.2.2), (q.1,q.2.1.val,q.2.2))) =
    ∑ y ∈ P.B, ∑ y' ∈ P.B, ∑ z : Short t D m X,
      f (draw (fixed P ⟨g,x,y,y'⟩ z.1 z.2.1 z.2.2.1) z.2.2.2) := by
  let F := fun (y y' : Equiv.Perm (Fin n)) (z : Short t D m X) =>
    f (draw (fixed P ⟨g,x,y,y'⟩ z.1 z.2.1 z.2.2.1) z.2.2.2)
  have he := Equiv.sum_comp (regroup P) (fun q => F q.1.val q.2.1.val q.2.2)
  rw [Fintype.sum_prod_type (α₁ := Shifts t D), Fintype.sum_prod_type (α₁ := P.B)] at he
  simp_rw [Fintype.sum_prod_type (α₁ := T P) (α₂ := T P),
    Fintype.sum_prod_type (α₁ := P.B) (α₂ := Short t D m X)] at he
  refine he.trans ?_
  rw [← sum_coe_sort P.B]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_coe_sort P.B]

/-- Reindex the actual finite set of draws with no multiplicity, so the
identity applies to every statistic of the retained or abandoned draws. -/
theorem reindex :
    (∑ y ∈ draws P, f y) =
    ∑ g ∈ WideSet P, ∑ x : Lists u d t w, ∑ v : Shifts t D, ∑ p : T P, ∑ q : T P,
      f (broad P ⟨g,x,1,1⟩ v, (p.1,p.2.1.val,p.2.2), (q.1,q.2.1.val,q.2.2)) := by
  rw [draws, sum_image (PromoMass.injective P).injOn, tuples, sum_product, sum_product]
  simp_rw [per_block P f]
  refine sum_congr rfl fun g _ => ?_
  simp_rw [sum_product, Fintype.sum_prod_type (α₁ := Lists u d t w) (α₂ := Short t D m X)]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  rfl

#print axioms reindex
end Six.PromoReindex
