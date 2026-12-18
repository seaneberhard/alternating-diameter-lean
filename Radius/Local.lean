import Radius.LayerCost

/-! A large localized regular-representation vector and finite smoothing. -/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Babai
universe u
variable {G : Type u} [Group G] {S : Finset G} {R r b : ℝ}

open scoped RealInnerProductSpace
open Vtlean.NonVN.Marking
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (a : Rotation G E) {v z : E}

variable {x H η : ℝ} {n : ℕ}

lemma smooth_steps (h : Marking S) (hη : 0 ≤ η)
    (hen : 2*a.dirichlet S v ≤ 1) (hbudget : 2*a.dirichlet S v < n*η^2) :
    ∃ z : E, 2*a.dirichlet S z ≤ 1 ∧ ‖a.D S z‖ ≤ η ∧ dist v z ≤ n := by
  induction n generalizing v with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hbudget
    linarith [a.dirichlet_nonneg h v]
  | succ n ih =>
    by_cases h0 : ‖a.D S v‖ ≤ η
    · exact ⟨v,hen,h0,by rw [dist_self]; positivity⟩
    have hs := a.energy_drop h v
    have hl : η^2 < ‖a.D S v‖^2 := by nlinarith [lt_of_not_ge h0]
    rw [Nat.cast_succ] at hbudget
    obtain ⟨z,h1,h2,h3⟩ := ih (v:=a.halfWalk S v) (by linarith [sq_nonneg η]) (by linarith)
    have hd : dist v (a.halfWalk S v) ≤ 1 :=
      le_of_sq_le_sq (by linarith [a.half_dist h v]) zero_le_one
    refine ⟨z,h1,h2,?_⟩
    rw [Nat.cast_succ]
    exact (dist_triangle _ _ _).trans (by linarith)

lemma smooth (h : Marking S) (hx : 100 ≤ x)
    (hen : avg S (fun t => ‖a.delta v t‖^2) ≤ 1) :
    ∃ z : E, avg S (fun t => ‖a.delta z t‖^2) ≤ 1 ∧
      ‖a.step S z-z‖ ≤ exp (-218*x) ∧ ‖v-z‖ ≤ exp (439*x) := by
  let n := ⌊exp (436*x)⌋₊+1
  have hn : exp (436*x) < (n:ℝ) := by
    unfold n
    rw [Nat.cast_succ]; exact Nat.lt_floor_add_one _
  have hn' : (n:ℝ) ≤ exp (439*x) := by
    unfold n
    rw [Nat.cast_succ]
    exact (add_le_add (Nat.floor_le (exp_pos _).le) exp_zero.symm.le).trans
      (exp_sum_bound (x:=x) (by linarith) (by linarith) (by linarith))
  rw [a.energy_identity h v] at hen
  have hb : 1 < (n:ℝ)*exp (-218*x)^2 := by
    have ht := mul_lt_mul_of_pos_right hn (sq_pos_of_pos (exp_pos (-218*x)))
    have he : exp (436*x) * exp (-218*x)^2 = 1 := by
      rw [sq,←exp_add,←exp_add,show 436*x + (-218*x + -218*x) = 0 by ring,exp_zero]
    exact he.symm.trans_lt ht
  obtain ⟨z,h1,h2,h3⟩ := smooth_steps a h (exp_pos _).le (v:=v) hen (hen.trans_lt hb)
  refine ⟨z,?_,?_,?_⟩
  · rw [a.energy_identity h]; exact h1
  · rw [norm_sub_rev]; exact h2
  · rw [←dist_eq_norm]; exact h3.trans hn'

lemma delta_close (v z : E) (g : G) :
    ‖a.delta v g‖ ≤ ‖a.delta z g‖ + 2*‖v-z‖ := by
  have he : a.delta v g = a.delta z g + (a.act g (v-z)-(v-z)) := by
    rw [Rotation.delta,Rotation.delta,map_sub]; abel
  rw [he]
  refine norm_add_le_of_le le_rfl ?_
  rw [two_mul]
  exact norm_sub_le_of_le (a.norm_le _ _) le_rfl

open Regular

lemma disjoint_move (f : SquareSummable G) (hR : 0 ≤ R)
    (hf : ∀ y ∉ ball S R, f y = 0) (g : G) (hg : g ∉ ball S (R+R)) :
    ‖f‖ ≤ ‖(action G).delta f g‖ := by
  have ho : ⟪f,(action G).act g f⟫ = 0 := by
    rw [lp.inner_eq_tsum]
    refine Eq.trans (tsum_congr ?_) tsum_zero
    intro y
    rw [Real.inner_apply,apply_act]
    by_cases hy : y ∈ ball S R
    · have hn : y*g ∉ ball S R := by
        intro he
        apply hg
        simpa using mem_ball_mul hR hR (mem_ball_inv hy) he
      rw [hf _ hn,mul_zero]
    · rw [hf _ hy,zero_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Rotation.delta,norm_sub_rev,norm_sub_sq_real,ho]
  linarith [sq_nonneg ‖(action G).act g f‖]


lemma scaled_cutoff {w : ℝ} (h : Marking S) (hR : 0 ≤ R) (hw : 1 ≤ w)
    (hd : ((ball S (R+2*w)).card : ℝ) ≤ 2*((ball S R).card : ℝ)) :
    ∃ f : SquareSummable G, w/2 ≤ ‖f‖ ∧ (∀ y ∉ ball S (R+w), f y = 0) ∧
      avg S (fun s => ‖(action G).delta f s‖^2) ≤ 1 := by
  let c : ℝ := (√(2*(ball S R).card))⁻¹
  have hp : 0 < 2*((ball S R).card:ℝ) := mul_pos (by norm_num) (card_pos _ _)
  have hw' : 0 ≤ w := by linarith
  have hc : ‖c‖^2 = (2*((ball S R).card:ℝ))⁻¹ := by
    rw [Real.norm_eq_abs,sq_abs]
    unfold c
    rw [inv_pow,sq_sqrt hp.le]
  refine ⟨c • cutoff h hR hw',?_,?_,?_⟩
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_smul,mul_pow,hc,le_inv_mul_iff₀ hp]
    exact le_trans (by nlinarith [mul_nonneg hp.le (sq_nonneg w)]) (cutoff_lower h hR hw')
  · intro y hy
    change c * slope S R w y = 0
    rw [slope_off h hR hw' y hy, mul_zero]
  · refine le_trans (avg_le ?_) (avg_const h 1).le
    intro s hs
    rw [Rotation.delta,map_smul,←smul_sub,norm_smul,mul_pow,hc,inv_mul_le_iff₀ hp,mul_one]
    exact (cutoff_edge h hR hw' hw hs).trans hd

/-- Smoothed cutoff with the displacement needed at exactly the input radius. -/
theorem localized (h : Marking S) (hx : 100 ≤ x)
    (hcount : 1000*(countStep H:ℝ) ≤ exp x)
    (hv : volume S (exp (440*x)) ≤ H) :
    ∃ z : SquareSummable G, avg S (fun s => ‖(action G).delta z s‖^2) ≤ 1 ∧
      ‖(action G).step S z-z‖ ≤ exp (-218*x) ∧
      ∀ g : G, ‖(action G).delta z g‖ ≤ exp (440*x)*exp (-x) →
        g ∈ ball S (exp (440*x)/2) := by
  let w := 100*exp (439*x)
  have hw : 1 ≤ w := by unfold w; linarith [Real.add_one_le_exp (439*x)]
  have hr : exp (440*x) = exp x * exp (439*x) := by
    rw [←exp_add]; congr 1; ring
  have hm : countStep H*(2*w) ≤ exp (440*x)/4 := by
    rw [hr]
    unfold w
    linarith [mul_le_mul_of_nonneg_right hcount (exp_pos (439*x)).le,
      mul_pos (exp_pos x) (exp_pos (439*x))]
  obtain ⟨r,hr0,hr1,hr2⟩ := small_doubling hv (by linarith : 0 < w)
    (hm.trans (by linarith [exp_pos (440*x)]))
  obtain ⟨f,hf,hf',hen⟩ := scaled_cutoff h hr0 hw hr2
  obtain ⟨z,hz,hd,hclose⟩ := smooth (action G) h hx (v:=f) hen
  refine ⟨z,hz,hd,?_⟩
  intro g hg
  by_contra hfar
  have hdis := disjoint_move f (by linarith : 0 ≤ r+w) hf' g
    (fun h' => hfar (ball_mono (by linarith) h'))
  rw [←exp_add,show 440*x + -x = 439*x by ring] at hg
  unfold w at hf
  linarith only [hf,hdis,hg,hclose,delta_close (action G) f z g,exp_pos (439*x)]

end Babai
