import Radius.Spectral

/-! Off-diagonal and full displacement estimates on words. -/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Babai
universe u
variable {G : Type u} [Group G] {S : Finset G} {R r b : ℝ}

open scoped RealInnerProductSpace
open Vtlean.NonVN.Marking
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a : Rotation G E} {v z : E}

namespace Model
variable {x H W : ℝ} (d : Model a S v x H)

lemma adj_compl (z w : E) : ⟪(1-d.p.P) z,w⟫ = ⟪z,(1-d.p.P) w⟫ := by
  rw [sub_apply,sub_apply,one_apply_eq_self,
    one_apply_eq_self,inner_sub_left,inner_sub_right,d.selfAdj]

lemma reverse_loss (g : G) (w : E) :
    ‖(1-d.p.P) (a.act g (d.p.P w))‖ ≤ d.p.loss g⁻¹ * ‖w‖ := by
  let y := (1-d.p.P) (a.act g (d.p.P w))
  have hp : 0 ≤ d.p.loss g⁻¹ := norm_nonneg _
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with h | h
  · rw [←h]; exact mul_nonneg hp (norm_nonneg _)
  apply le_of_mul_le_mul_right _ h
  have he : ⟪y,y⟫ = ⟪w, (d.p.P * d.p.act g⁻¹ * (1-d.p.P)) y⟫ := by
    conv_lhs => lhs; unfold y
    rw [d.adj_compl,real_inner_comm,a.pair,real_inner_comm,d.selfAdj,
      d.same,mul_apply_eq_comp,mul_apply_eq_comp]
  rw [←sq,←real_inner_self_eq_norm_sq,he]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  have hl : ‖(d.p.P * d.p.act g⁻¹ * (1-d.p.P)) y‖ ≤ d.p.loss g⁻¹ * ‖y‖ :=
    ContinuousLinearMap.le_opNorm _ _
  exact (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans_eq (by ring)

lemma move_compl (g : G) (w : E) :
    ‖(1-d.p.P) (a.act g w)‖ ≤ d.p.loss g⁻¹ * ‖w‖ + ‖(1-d.p.P) w‖ := by
  have he : d.p.P w + (1-d.p.P) w = w := by
    rw [sub_apply,one_apply_eq_self,add_sub_cancel]
  conv_lhs => rw [←he]
  rw [map_add,map_add]
  refine norm_add_le_of_le (d.reverse_loss g w) ?_
  exact ((1-d.p.P).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) d.p.compl).trans (a.norm_le _ _))

lemma word_discarded (h : Marking S) (hW : 0 ≤ W) {g : G} (hg : g ∈ ball S W) :
    ‖(1-d.p.P) (a.delta v g)‖ ≤ W*(exp (-4*x)+exp (-9*x)*(W*exp x)) := by
  obtain ⟨w,hw,hl,rfl⟩ := (mem_ball_iff hW).mp hg
  apply le_trans _ (mul_le_mul_of_nonneg_right hl (by positivity))
  clear hg
  induction w with
  | nil => simp [delta_one]
  | cons t w ih =>
    rw [List.forall_mem_cons] at hw
    rw [List.length_cons,Nat.cast_succ] at hl
    have ht : t ∈ S := hw.1.elim id (fun hu => inv_inv t ▸ h.symm _ hu)
    have hl' : (w.length:ℝ) ≤ W := by linarith
    have hw' := (mem_ball_iff hW).mpr ⟨w,hw.2,hl',rfl⟩
    have hv := word_bound a h.symm (exp_pos _).le d.letter hW hw'
    have hu := d.move_compl t (a.delta v w.prod)
    have ht' := mul_le_mul (d.loss _ (h.symm _ ht)) hv (norm_nonneg _) (exp_pos _).le
    rw [List.prod_cons,cocycle,map_add,List.length_cons,Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    linarith only [hu,ht',d.discarded t ht,ih hw.2 hl']

lemma short_discarded (h : Marking S) (hx : 100 ≤ x) {g : G}
    (hg : g ∈ ball S (exp (2*x))) :
    ‖(1-d.p.P) (a.delta v g)‖ ≤ 2 * exp (-2*x) := by
  refine (d.word_discarded h (exp_pos _).le hg).trans ?_
  rw [mul_add,←exp_add,←exp_add,←exp_add,←exp_add,two_mul (exp (-2*x))]
  exact add_le_add (exp_le_exp.mpr (by linarith)) (exp_le_exp.mpr (by linarith))

private lemma total_budget (hx : 100 ≤ x) :
    2*(exp (-5*x)+2*(exp (2*x)+2*exp (2*x))*exp (-9*x))*
      ((exp (2*x)+2*(exp (2*x)+0))*exp x) + 2*exp (-2*x) ≤ exp (-x) := by
  have hh : exp (-5*x) + 2*(exp (2*x)+2*exp (2*x))*exp (-9*x) ≤ 7*exp (-5*x) := by
    have hl : exp (2*x)*exp (-9*x) ≤ exp (-5*x) := by
      rw [← exp_add,exp_le_exp]; linarith
    linarith only [hl]
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 2)) (show 0 ≤ (exp (2*x)+2*(exp (2*x)+0))*exp x by positivity)
  refine (add_le_add hh' le_rfl).trans ?_
  have he : exp (-5*x) * exp (2*x) * exp x = exp (-2*x) := by
    rw [←exp_add,←exp_add]; congr 1; ring
  linarith only [he,exp_coeff (x:=x) (show 44 ≤ exp x by linarith [large_exp hx])
    (show x+ -2*x ≤ -x by linarith)]

theorem bracket_small (h : Marking S) (hx : 100 ≤ x) {y z g : G}
    (hy : y ∈ ball S (exp (2*x))) (hz : z ∈ ball S (exp (2*x)))
    (hg : g ∈ ball S (exp (2*x)))
    (hw : g⁻¹*bracket y z*g ∈ ball S (exp (2*x)))
    (hmy : d.p.move y ≤ exp (-5*x)) (hmz : d.p.move z ≤ exp (-5*x)) :
    ‖a.delta v (g⁻¹*bracket y z*g)‖ ≤ exp (-x) := by
  have hstep : ∀ s ∈ S, d.p.orbitSize v s ≤ exp x := by
    intro s hs
    rw [Compression.orbitSize,d.same]
    exact d.letter s hs
  have hm := d.p.orbit_motion h.symm (exp_pos _).le d.loss (exp_pos _).le hstep
    (exp_pos _).le (exp_pos _).le le_rfl hy hz hg (one_ball S 0)
    (exp_pos _).le hmy hmz
  rw [mul_one,dist_eq_norm,Compression.orbit,Compression.orbit,d.same,map_one,
    one_apply_eq_self,sub_self,map_zero,sub_zero] at hm
  let w := a.delta v (g⁻¹*bracket y z*g)
  have he : d.p.P w + (1-d.p.P) w = w := by
    rw [sub_apply,one_apply_eq_self,add_sub_cancel]
  change ‖w‖ ≤ _
  conv_lhs => rw [←he]
  exact (norm_add_le_of_le hm (d.short_discarded h hx hw)).trans (total_budget hx)

end Model
end Babai
