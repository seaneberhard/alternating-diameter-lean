import Improved.Brackets

/-!
# Intersections with a relabelled set
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}


lemma hit_first (h : Draw μ) (U V : Finset (Fin n)) :
    (1-1/(n:ℝ))/n * V.card * U.card ≤
      μ.mean (fun g => ((U ∩ pull g V).card:ℝ)) ∧
    μ.mean (fun g => ((U ∩ pull g V).card:ℝ)) ≤
      (1+1/(n:ℝ))/n * V.card * U.card := by
  have eq (g : A n) : U ∩ pull g V = U.filter fun x => g.val x ∈ V := by
    ext x
    simp
  simp_rw [eq]
  rw [μ.mean_count _ (fun x g => g.val x ∈ V)]
  constructor
  · rw [mul_comm]
    exact sum_real_lower _ (fun x _ => (twoMean h x V).1)
  rw [mul_comm _ (U.card:ℝ)]
  exact sum_real_upper _ (fun x _ => (twoMean h x V).2)

lemma hit_second (h : Draw μ) (U V : Finset (Fin n)) :
    μ.mean (fun g => ((U ∩ pull g V).card:ℝ)^2) ≤
    μ.mean (fun g => ((U ∩ pull g V).card:ℝ)) +
      (U.card:ℝ)^2 * ((1+4/(n:ℝ))/(n:ℝ)^2*(V.card:ℝ)^2) := by
  have eq (g : A n) : U ∩ pull g V = U.filter fun x => g.val x ∈ V := by
    ext x
    simp
  have np := h.tall.pos
  simp_rw [eq]
  apply μ.second_count _ (fun x g => g.val x ∈ V) (by positivity)
  intro x _ y _ xy
  rw [sq (V.card:ℝ)]
  exact pairMean h xy _ _

lemma hit_square (h : Draw μ) (U V : Finset (Fin n)) :
    μ.mean (fun g => ((U ∩ pull g V).card:ℝ)^2) ≤
    (2*V.card/n)*U.card + (2*(V.card:ℝ)^2/(n:ℝ)^2)*(U.card:ℝ)^2 := by
  have np := h.tall.pos
  have n4 : (4:ℝ) ≤ n := by linarith only [h.tall.huge]
  apply (hit_second h U V).trans
  apply add_le_add
  · apply (hit_first h U V).2.trans
    rw [mul_div_right_comm]
    gcongr
    linarith only [(div_le_one np).mpr h.tall.one.le]
  rw [mul_comm, mul_div_right_comm 2]
  gcongr
  linarith only [(div_le_one np).mpr n4]

lemma hit_variance (h : Draw μ) (U V : Finset (Fin n)) :
    μ.mean (fun g => (((U ∩ pull g V).card:ℝ)-(U.card:ℝ)*V.card/(n:ℝ))^2) ≤
    10*((U.card:ℝ)*V.card/(n:ℝ)) := by
  let z := (U.card:ℝ)*V.card/(n:ℝ)
  let f := fun g : A n => ((U ∩ pull g V).card:ℝ)
  have np := h.tall.pos
  have unn : (U.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ U |>.trans_eq (Fintype.card_fin _))
  have vnn : (V.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ V |>.trans_eq (Fintype.card_fin _))
  have z0 : 0 ≤ z := by unfold z;positivity
  have zn : z ≤ n := by unfold z;rw [div_le_iff₀ np]; gcongr
  have lo : (1-1/(n:ℝ))*z ≤ μ.mean f :=
    le_trans (le_of_eq (by unfold z;ring)) (hit_first h U V).1
  have hi : μ.mean f ≤ (1+1/(n:ℝ))*z :=
    (hit_first h U V).2.trans_eq (by unfold z;ring)
  have sqr : μ.mean (fun g => (f g)^2) ≤ μ.mean f+(1+4/(n:ℝ))*z^2 :=
    (hit_second h U V).trans_eq (by unfold f z;ring)
  have eq (g : A n) : (f g-z)^2 = (f g)^2-(2*z)*f g+z^2 := by ring
  change μ.mean (fun g => (f g-z)^2) ≤ 10*z
  simp_rw [eq]
  rw [μ.mean_add,μ.mean_sub,μ.const,μ.scale]
  have w : z^2/n ≤ z := (div_le_iff₀ np).mpr (by nlinarith only [z0,zn])
  have t : z/n ≤ z := div_le_self z0 h.tall.one.le
  have l := mul_le_mul_of_nonneg_left lo z0
  simp only [div_eq_mul_inv] at sqr hi w t l
  linarith only [sqr,hi,l,w,t,z0]

end Diameter250.Initial.Duo
