import Ten.ConjugateMarks
import Mathlib.Tactic.Module

/-!
# A corrected displacement ball

The centre may differ from the vector being tested. Retaining the
correction in the threshold gives a uniform lower bound on the mass.
-/

open Real Filter Equiv Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Ten.Centres

open Charge

variable {G E : Type*} [Group G] [Fintype G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : Acting G E) (ξ : E) {z : E} {s W δ : ℝ}

def ball (z : E) (s W : ℝ) :=
  univ.filter (fun g => ‖a.act g ξ-z‖^2 ≤ s*W^2+2*‖z-ξ‖^2)

theorem inBall (g : G) : g ∈ ball a ξ z s W ↔ ‖a.act g ξ-z‖^2 ≤ s*W^2+2*‖z-ξ‖^2 := by
  simp [ball]

theorem centred (p : Law G) :
    (1-prob p (ball a ξ z s W))*(s*W^2+2*‖z-ξ‖^2) ≤
      cost ξ (a.walk p ξ) z + 2*‖z-ξ‖^2 := by
  rw [← a.corrected,prob,← p.total,← sum_sub_distrib,Finset.sum_mul]
  refine sum_le_sum fun g _ => ?_
  by_cases b : g ∈ ball a ξ z s W
  · rw [flag,ite_eq_left b,mul_one,sub_self,zero_mul]
    exact mul_nonneg (p.nn _) (sq_nonneg _)
  · rw [flag,ite_eq_right b,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge (mt (inBall a ξ g).mpr b)) (p.nn _)

theorem retained (p : Law G) (hw : 0 < W) (hs : 0 < s) (hz : ‖z-ξ‖^2 ≤ W^2)
    (hd : 0 < δ) (paid : cost ξ (a.walk p ξ) z ≤ (s-2*δ*(s+2))*W^2) :
    2*δ ≤ prob p (ball a ξ z s W) := by
  have h := centred a ξ (s:=s) (W:=W) (z:=z) p
  apply le_of_mul_le_mul_right _ (by positivity : 0 < s*W^2+2*‖z-ξ‖^2)
  linarith only [h,paid,mul_le_mul_of_nonneg_left hz hd.le]

theorem stepOffset (p : Law G) {u : ℝ} (hw : 0 < W) (hu : u ≤ 1)
    (e : bias ξ (a.walk p ξ) ≤ u*W^2) (hz : ‖z-ξ‖^2 ≤ W^2) :
    ‖mid (a.walk p ξ) z-ξ‖^2 ≤ W^2 := by
  have le := (a.offset ξ p).trans (e.trans (mul_le_of_le_one_left (sq_nonneg _) hu))
  let v := a.walk p ξ
  have e₁ : ‖v-ξ‖ ≤ W := le_of_sq_le_sq le hw.le
  have e₂ : ‖z-ξ‖ ≤ W := le_of_sq_le_sq hz hw.le
  have m : mid v z-ξ = (2:ℝ)⁻¹ • ((v-ξ)+(z-ξ)) := by unfold mid; module
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [m,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith only [norm_add_le (v-ξ) (z-ξ),e₁,e₂]

theorem smallBall {R : ℝ} (hw : 0 < W) (hr : 0 ≤ R)
    (hs : s ≤ R^2) (hz : ‖z-ξ‖^2 ≤ W^2) (g : G) (hg : g ∈ ball a ξ z s W) :
    (a.gauge ξ).dist g ≤ (R+4)*W := by
  have h := (inBall a ξ g).mp hg
  have p : ‖a.act g ξ-z‖ ≤ (R+2)*W := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h,hz,mul_le_mul_of_nonneg_right hs (sq_nonneg W),
      mul_nonneg hr (sq_nonneg W),sq_nonneg W]
  change ‖a.act g ξ-ξ‖ ≤ _
  linarith only [p,hw,norm_sub_le_norm_sub_add_norm_sub (a.act g ξ) z ξ,
    le_of_sq_le_sq hz hw.le]

end Ten.Centres
end

/-!
## Comparing centres before and after the insertion

The small displacement of the conjugated marks at a moving vector
controls the loss of the quadratic form at the next centre.
-/

open Real Filter Equiv Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Ten.Centres

open Charge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : E →ₗ[ℝ] E} {δ W s : ℝ}

theorem transfer (sym : Sym P) (pos : Nonneg P) (m v : E) (hd : 0 < δ)
    (low : D P v ≤ δ^2*W^2) :
    D P m ≤ (1+δ)*‖m-v‖^2+(δ+δ^2)*W^2 := by
  have e : D P (v-δ • (m-v)) + δ*D P m =
      (1+δ)*D P v + δ*(1+δ)*D P (m-v) := by
    unfold D
    simp only [map_smul,map_sub,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right]
    ring
  have a := sym.pos (v-δ • (m-v))
  have b : D P (m-v) ≤ ‖m-v‖^2 := by
    rw [D,inner_sub_left,real_inner_self_eq_norm_sq]
    exact sub_le_self _ (pos _)
  apply le_of_mul_le_mul_left _ hd
  linarith only [e,a,mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ δ*(1+δ)),
    mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 1+δ)]

theorem toward (sym : Sym P) (pos : Nonneg P) (m v ξ : E) (hd : 0 < δ)
    (low : D P v ≤ δ^2*W^2) (offset : ‖m-ξ‖^2 ≤ W^2)
    (cap : ‖v-m‖^2 ≤ s*W^2+2*‖m-ξ‖^2) :
    ‖m‖^2 - ⟪P m,m⟫ ≤ (s+δ*(s+3+δ))*W^2 + 2*‖m-ξ‖^2 := by
  have t := transfer sym pos m v hd low
  rw [norm_sub_rev m v,D,inner_sub_left,real_inner_self_eq_norm_sq] at t
  linarith only [t,mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 1+δ),
    mul_le_mul_of_nonneg_left offset hd.le]

variable {I G : Type*} [Group G] [Fintype G] [Fintype I] [Nonempty I]
    (h : I → G) (a : Acting G E) (ξ z : E) (p : Law G)

theorem shiftCost (g : G) (hd : 0 < δ)
    (near : ∀ i j, (a.gauge ξ).dist ((h i)⁻¹*h j) ≤ δ * W)
    (offset : ‖mid (a.walk p ξ) z-ξ‖^2 ≤ W^2)
    (inside : g ∈ ball a ξ (mid (a.walk p ξ) z) s W) :
    cost ξ (a.walk ((testLaw h g).gram.prod p) ξ) z ≤
      2*((s+δ*(s+3+δ))*W^2) + bias ξ (a.walk p ξ) := by
  rw [a.walkProd,mul_apply_eq_comp]
  have sym := a.symGram (testLaw h g)
  have pos := a.gramPositive (testLaw h g)
  have upper (u : E) : ⟪a.walk (testLaw h g).gram u,u⟫ ≤ ‖u‖^2 :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (sym.short _) (norm_nonneg _)).trans
      (pow_two _).symm.le)
  exact insert _ sym.adj upper ξ (a.walk p ξ) z _
    (toward sym pos _ _ _ hd (nearMark h a ξ near g) offset ((inBall a ξ g).mp inside))

end Ten.Centres
end

/-!
## One gain in volume

A displaced mark is applied to a fresh sample. Its conjugator may be
any element of the next corrected ball. Small fibres are needed only
in a single, larger ball centred at the original vector.
-/

open Real Filter Equiv Finset
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Ten.Centres
open Ten.Involution Ten.Twist

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [Nonempty I]
    (a : Acting H E) (ξ : E)

def zone (r : ℝ) := univ.filter fun g => (a.gauge ξ).dist g ≤ r

structure Marks (h : I → H) (R W L δ : ℝ) (f : ℕ) : Prop where
  few : 1/(Fintype.card I:ℝ) ≤ δ
  near : ∀ i j, (a.gauge ξ).dist ((h i)⁻¹*h j) ≤ δ*W
  many : ∀ i j, i ≠ j → f ≤ fixedCount (Fin n) ((h i)⁻¹*h j)
  thin : ∀ i j, i ≠ j → Thin (zone a ξ ((R+4)*W)) ((h i)⁻¹*h j) L

theorem Thin.subset {G : Type*} [Group G] {T S : Finset G} {h : G} {L : ℝ}
    (thin : Thin T h L) (sub : S ⊆ T) : Thin S h L := by
  intro b
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (thin b)
  intro g hg
  exact mem_filter.mpr ⟨sub (mem_filter.mp hg).1,(mem_filter.mp hg).2⟩

variable {t f : ℕ} {p : Law H} {h : I → H} {z : E} {W R L δ s e u : ℝ}

theorem firstVolume (hit : traceAt p.gram.w (fun g : H => g.val) t 1 ≤ 2)
    (hw : 0 < W) (hz : ‖z-ξ‖^2 ≤ W^2) (hd : 0 < δ) (hs : 0 < s)
    (pay : bias ξ (a.walk p.gram ξ) ≤ u*W^2)
    (slack : u ≤ s-2*δ*(s+2)) :
    δ*(n.descFactorial t:ℝ) ≤ (ball a ξ z s W).card := by
  have mass := retained a ξ p.gram hw hs hz hd (by
    linarith only [start ξ (a.walk p.gram ξ) z,pay,
      sq_nonneg ‖a.walk p.gram ξ-ξ+(z-ξ)‖,mul_le_mul_of_nonneg_right slack (sq_nonneg W)])
  let S := ball a ξ z s W
  have bound : prob p.gram S * (n.descFactorial t:ℝ) ≤ (S.card:ℝ)*2 := by
    unfold prob flag
    rw [← nsmul_eq_mul,← Finset.sum_const,Finset.sum_mul]
    simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
      univ_inter]
    exact sum_le_sum fun g _ => atom hit g
  linarith only [bound,mul_le_mul_of_nonneg_right mass (Nat.cast_nonneg (α:=ℝ) (n.descFactorial t))]

theorem moreVolume (hit : traceAt p.gram.w (fun g : H => g.val) t 1 ≤ 2)
    (mark : Marks a ξ h R W L δ f) (hw : 0 < W) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hz : ‖z-ξ‖^2 ≤ W^2) (hd : 0 < δ) (hs : 0 < s) (he : e ≤ R^2)
    (hu : u ≤ 1) (pay : bias ξ (a.walk p.gram ξ) ≤ u*W^2)
    (slack : 2*(e+δ*(e+3+δ))+u ≤ s-2*δ*(s+2)) :
    ((ball a ξ (mid (a.walk p.gram ξ) z) e W).card:ℝ)*δ*(f.descFactorial t:ℝ) ≤
      (ball a ξ z s W).card*(L*2) := by
  have zm := stepOffset a ξ p.gram hw hu pay hz
  refine growth h hit hl mark.many (fun i j ne => (mark.thin i j ne).subset ?_) _
    mark.few ?_
  · intro g inside
    exact mem_filter.mpr ⟨mem_univ _,smallBall a ξ hw hr he zm g inside⟩
  · intro g inside
    apply retained a ξ _ hw hs hz hd
    linarith only [shiftCost h a ξ z p.gram g hd mark.near zm inside,
      pay,mul_le_mul_of_nonneg_right slack (sq_nonneg W)]

end Ten.Centres
end

#print axioms Ten.Centres.retained
#print axioms Ten.Centres.smallBall
#print axioms Ten.Centres.shiftCost
#print axioms Ten.Centres.firstVolume
#print axioms Ten.Centres.moreVolume
