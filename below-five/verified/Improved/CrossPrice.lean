import Improved.EdgePins

/-!
# The cost of exposing one edge

Write Y = v⁻¹ g v. On an exposed branch v agrees with w on D. For a
new source pair x,y there are few possible values of (v x,v y) for which
Yx or Yy hits an old letter or one of x,y. In every other case, failure
to hit the large orbital determines four new values of v once the two
source images and two target vertices are given.
-/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Blocks
open Classical Nest Paths
variable {n m : ℕ} {B : Finset (A n)} {g v w : A n}
    {D : Finset (Fin n)} {x y z : Fin n} {q : ℝ}
    {μ : Law B} {H : Subgroup (A n)} {E : Finset (Fin n × Fin n)}
    {C : A n → Prop}


def clash (D : Finset (Fin n)) (w g : A n) :=
  fixed g ∪ (D.image w.val).image g.val.symm

def hazards (D : Finset (Fin n)) (w g : A n) : Finset (Fin n × Fin n) :=
  (clash D w g ×ˢ univ) ∪ (univ ×ˢ clash D w g) ∪
  univ.image (fun z => (z,g.val z)) ∪ univ.image (fun z => (g.val z,z))

lemma clash_card (D : Finset (Fin n)) (w g : A n) :
    (clash D w g).card ≤ (fixed g).card + D.card :=
  (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans card_image_le) _)

lemma hazard_card (t : Size n q) (count : D.card ≤ 5000)
    (hi : ((fixed g).card:ℝ) ≤ q^990) (w : A n) :
    ((hazards D w g).card:ℝ) ≤ 6*(n:ℝ)*q^990 := by
  have b : (clash D w g).card ≤ (fixed g).card + 5000 :=
    (clash_card _ _ _).trans (Nat.add_le_add_left count _)
  have e : (hazards D w g).card ≤ ((fixed g).card+5000)*n +
      n*((fixed g).card+5000)+n+n := by
    apply (card_union_le _ _).trans
    refine Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans ?_) ?_)) ?_
    · rw [card_product,card_product,card_univ,Fintype.card_fin]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ b) (Nat.mul_le_mul_left _ b)
    · exact card_image_le.trans (by simp)
    · exact card_image_le.trans (by simp)
  have h : ((hazards D w g).card:ℝ) ≤ (((fixed g).card:ℝ)+5000)*n +
      n*(((fixed g).card:ℝ)+5000)+n+n := by exact_mod_cast e
  linarith only [h,mul_le_mul_of_nonneg_left hi t.large.pos.le,
    mul_le_mul_of_nonneg_left (t.sliver (by decide : 0 < 990)) t.large.pos.le,t.large.pos]

lemma touches (pins : Pins D C) (hw : C w) (hv : C v) (h : (back v g).val x ∈ D) :
    v.val x ∈ clash D w g := by
  apply mem_union_right
  apply mem_image.mpr
  refine ⟨w.val ((back v g).val x),mem_image_of_mem _ h,?_⟩
  rw [← pins v w hv hw _ h,back_val,Equiv.symm_apply_apply]

lemma is_fresh (pins : Pins D C) (hw : C w) (hv : C v)
    (good : (v.val x,v.val y) ∉ hazards D w g) :
    (back v g).val x ∉ insert x (insert y D) ∧ (back v g).val y ∉ insert x (insert y D) := by
  have a : v.val x ∉ clash D w g := fun h => good
    (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨h,mem_univ _⟩))))
  have b : v.val y ∉ clash D w g := fun h => good
    (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨mem_univ _,h⟩))))
  constructor
  · intro d
    rcases mem_insert.mp d with h|k
    · exact a (mem_union_left _ (mem_fixed.mpr ((back_val v g x).symm.trans (congrArg v.val h))))
    rcases mem_insert.mp k with h|l
    · exact good (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨v.val x,mem_univ _,Prod.ext rfl ((back_val v g x).symm.trans (congrArg v.val h))⟩)))
    exact a (touches pins hw hv l)
  intro d
  rcases mem_insert.mp d with h|k
  · exact good (mem_union_right _ (mem_image.mpr
      ⟨v.val y,mem_univ _,Prod.ext ((back_val v g y).symm.trans (congrArg v.val h)) rfl⟩))
  rcases mem_insert.mp k with h|l
  · exact b (mem_union_left _ (mem_fixed.mpr ((back_val v g y).symm.trans (congrArg v.val h))))
  exact b (touches pins hw hv l)

lemma branch_price (t : Size n q) (count : D.card ≤ 5000)
    (hi : ((fixed g).card:ℝ) ≤ q^990) (w : A n)
    (sparse : (Eᶜ.card:ℝ) * (2/(n:ℝ))^2 ≤ (q^5)⁻¹) :
    ((hazards D w g).card:ℝ)*(2/n)^2 +
      ((n:ℝ)*n)*(Eᶜ.card:ℝ)*(2/n)^4 ≤ (q^4)⁻¹ := by
  have np := t.large.pos
  have qp := t.pos
  have a : ((hazards D w g).card:ℝ)*(2/n)^2 ≤ 24*(q^5)⁻¹ := by
    apply (mul_le_mul_of_nonneg_right (hazard_card t count hi w) (sq_nonneg _)).trans
    field_simp
    have f := t.below (by decide : 995 ≤ 1000)
    linarith only [f]
  have b : ((n:ℝ)*n)*(Eᶜ.card:ℝ)*(2/n)^4 = 4*((Eᶜ.card:ℝ)*(2/n)^2) := by
    field_simp
    ring
  have u : 28*(q^5)⁻¹ ≤ (q^4)⁻¹ := by
    field_simp
    linarith only [t.big]
  linarith only [a,b,u,sparse]

end Babai.Alt.Blocks
