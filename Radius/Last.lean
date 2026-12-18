import Radius.LayerCost

/-! The period subgroup, its derived layers and the whole-ball inclusion.
The short normal generation argument follows Vtlean.NonVN.OneStep. -/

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

variable {x H : ℝ} {T U : Finset G} {m : ℕ}

lemma half_card_lt (hS : Subgroup.closure (S : Set G) = ⊤) (hR : 2 ≤ R)
    (hproper : ¬ ∀ x, x ∈ ball S R) : (ball S (R/2)).card < (ball S R).card := by
  have hsub : ball S (R/2) ⊆ ball S R := ball_mono (by linarith)
  refine Finset.card_lt_card ⟨hsub, fun he => hproper ?_⟩
  have step (x : G) (hx : x ∈ ball S (R/2)) (y : G) (hy : y ∈ ball S 1) :
      x*y ∈ ball S (R/2) :=
    he (ball_mono (by linarith : R/2+1 ≤ R)
      (mem_ball_mul (by linarith) zero_le_one hx hy))
  intro z
  have hz : z ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  exact hsub (Subgroup.closure_induction_right (p := fun x _ => x ∈ ball S (R/2))
    (one_ball S _) (fun x _ y hy hx => step x hx y (subset_ball le_rfl hy))
    (fun x _ y hy hx => step x hx _ (mem_ball_inv (subset_ball le_rfl hy))) hz)

lemma last_layer (d : Model a S v x H) (h : Marking S)
    (hx : 1000 ≤ x) (hm : (m:ℝ) ≤ exp x)
    (hT : T ⊆ ball S (2*exp x + 2*(m:ℝ))) (hstart : ∀ t ∈ T, d.p.move t ≤ 1/100) :
    ∀ y ∈ layer S T m (depth (3*x)), ‖a.delta v y‖ ≤ exp (-x) := by
  have hx' : 100 ≤ x := by linarith
  have hcost := depth_budget hx hm
  have hν : 0 ≤ error x m := by unfold error; positivity
  have hw : 0 ≤ 2*exp x + 2*(m:ℝ) := by positivity
  have hcomm : CommBound S (exp (2*x)) m (error x m) d.p.move :=
    d.p.comm_bound h.symm (exp_pos _).le d.loss (exp_pos _).le _
  have hi := Nat.sub_le (depth (3*x)) 1
  have hlen := layer_short hw hT hcost hi
  have hlen' := layer_short hw hT hcost le_rfl
  have ht := layer_displacement hw hT hcost hν (by linarith [error_small hx' hm])
    hcomm hstart hi
  have hm' : (m:ℝ) ≤ exp (2*x) := hm.trans (exp_le_exp.mpr (by linarith))
  intro y hy
  have hy' := hlen' hy
  have he : (depth (3*x) - 1) + 1 = depth (3*x) := by unfold depth; omega
  rw [← he] at hy
  obtain ⟨b,hb,c,hc,g,hg,rfl⟩ := layer_succ hy
  exact d.bracket_small h hx' (hlen hb) (hlen hc) (ball_mono hm' hg) hy'
    ((ht _ hb).trans (penultimate hx' hm)) ((ht _ hc).trans (penultimate hx' hm))

end Babai
