import Radius.Last
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# A minimising marking at the input radius

The marking is allowed to change. A nontrivial period would give new
generators whose entire radius-R ball lies in the old half-ball.
-/

open scoped Pointwise RealInnerProductSpace
open Real Vtlean.NonVN
noncomputable section
namespace Babai
universe u
variable {G : Type u} [Group G] {S : Finset G} {R x H : ℝ}

def MinimalAt (S : Finset G) (R : ℝ) : Prop :=
  ∀ T : Finset G, Subgroup.closure (T : Set G) = ⊤ →
    (ball S R).card ≤ (ball T R).card

lemma min_marking (gen : Subgroup.closure (S : Set G) = ⊤) (R : ℝ) :
    ∃ M : Finset G, Subgroup.closure (M : Set G) = ⊤ ∧ MinimalAt M R := by
  classical
  let p : ℕ → Prop := fun m => ∃ U : Finset G,
    Subgroup.closure (U : Set G) = ⊤ ∧ (ball U R).card = m
  have he : ∃ m, p m := ⟨_,S,gen,rfl⟩
  obtain ⟨M,g,eq⟩ := Nat.find_spec he
  exact ⟨M,g,fun T hT => eq.le.trans (Nat.find_min' he ⟨T,hT,rfl⟩)⟩

lemma MinimalAt.proper {M : Finset G} (minim : MinimalAt M R)
    (gen : Subgroup.closure (S : Set G) = ⊤) (proper : ¬ ∀ y, y ∈ ball S R) :
    ¬ ∀ y, y ∈ ball M R := by
  intro full
  have eq : ball S R = ball M R :=
    Finset.eq_of_subset_of_card_le (fun y _ => full y) (minim S gen)
  exact proper (eq.symm ▸ full)

lemma log_net : log 2001 ≤ 8 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2001)).mpr
  have p : (27:ℝ)/25 ≤ exp (8/100) := by linarith [Real.add_one_le_exp (8/100)]
  have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/25) p 100
  rw [←Real.exp_nat_mul,show ((100:ℕ):ℝ)*(8/100) = 8 by norm_num] at q
  exact (by norm_num : (2001:ℝ) ≤ (27/25)^100).trans q

variable [IsSimpleGroup G]

lemma derived_full (hna : ¬ IsMulCommutative G) (i : ℕ) :
    derived (⊤ : Subgroup G) i = ⊤ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [derived,ih,←commutator_def]
    exact (inferInstance : (commutator G).Normal).eq_bot_or_eq_top.resolve_left
      (fun h => hna ((commutator_eq_bot_iff G).mp h))

open Vtlean.NonVN.Marking
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {a : Rotation G E} {v : E}

/-- Either a net in the compressed operator space has distinct labels
for all elements of the small ball, or its periods yield a better marking. -/
theorem no_periods (hna : ¬ IsMulCommutative G)
    (d : Model a S v x H) (h : Marking S)
    (hx : 1000 ≤ x) (hH : 1 ≤ H) (hc : 4*H ≤ exp x)
    (hvol : volume S (exp (440*x)) ≤ H)
    (minimal : MinimalAt S (exp (440*x)))
    (proper : ¬ ∀ y, y ∈ ball S (exp (440*x)))
    (hsep : ∀ g : G, ‖a.delta v g‖ ≤ exp (440*x)*exp (-x) →
      g ∈ ball S (exp (440*x)/2)) :
    volume S (exp x) ≤ 8*(d.p.rank:ℝ)^2 := by
  let m := countStep H
  let P := d.p.periods S (exp x) (exp (-9*x))
  let T := conjugates S P (m-1)
  let N := Subgroup.normalClosure (P : Set G)
  have hx' : 100 ≤ x := by linarith
  have hm : (m:ℝ) ≤ exp x := (countStep_le (by linarith : 0 ≤ H)).trans (by linarith)
  have hfin := d.finite
  have hδ := (exp_pos (-9*x)).le
  obtain ⟨F,_,hcount,hcover⟩ := d.p.small_cover h.symm hδ d.loss (exp_pos x).le
  have hP : P ⊆ ball S (2*exp x) := fun _ ht => (d.p.mem_periods.mp ht).1
  have hT : T ⊆ ball S (2*exp x+2*(m:ℝ)) := by
    apply (conjugates_length (by positivity) hP (m-1)).trans
    exact ball_mono (by linarith [show ((m-1:ℕ):ℝ) ≤ m by exact_mod_cast Nat.sub_le m 1])
  have hgen : Subgroup.closure (T : Set G) = N :=
    milnor h.gen (by positivity) hP (seed_budget hx' hm) (countStep_volume hvol)
  have hw : 0 ≤ 2*exp x + 2*(m:ℝ) := by positivity
  have hstart : ∀ t ∈ T, d.p.move t ≤ 1/100 := fun t ht =>
    (d.p.conjugate_periods (m:=m) h.symm hδ d.loss t ht).trans (starts_small hx' hm)
  have hsym : ∀ t ∈ T, t⁻¹ ∈ T := conjugates_symm d.p.periods_symm S (m-1)
  have hl : ∀ i ≤ depth (3*x), Subgroup.closure (layer S T m i : Set G) = derived N i ∧
      layer S T m i ⊆ ball S (exp (2*x)) := fun _ hi =>
    ⟨layer_generates h.gen hw hT hgen (depth_budget hx hm) (milnor_budget hx' hm)
      (countStep_volume hvol) hi, layer_short hw hT (depth_budget hx hm) hi⟩
  have hcover' : ∀ y ∈ ball S (exp x), ∃ z ∈ F, z⁻¹*y ∈ N := by
    intro y hy
    obtain ⟨z,hz,hmem⟩ := hcover y hy
    exact ⟨z,hz,Subgroup.subset_normalClosure hmem⟩
  rcases (inferInstance : N.Normal).eq_bot_or_eq_top with bot | top
  · have hsub : ball S (exp x) ⊆ F := by
      intro y hy
      obtain ⟨z,hz,hzy⟩ := hcover' y hy
      rw [bot,Subgroup.mem_bot,inv_mul_eq_one] at hzy
      exact hzy ▸ hz
    exact (Real.log_le_iff_le_exp (card_pos S (exp x))).mpr
      ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (Compression.cover_count log_net hcount))
  · let W := layer S T m (depth (3*x))
    have gen : Subgroup.closure (W : Set G) = ⊤ := by
      rw [show Subgroup.closure (W : Set G) = derived N (depth (3*x)) from (hl _ le_rfl).1,
        top,derived_full hna]
    have inc : ball W (exp (440*x)) ⊆ ball S (exp (440*x)/2) := fun y hy =>
      hsep y (word_bound a (layer_symm hsym _ _ _) (exp_pos _).le
        (last_layer d h hx hm hT hstart) (exp_pos _).le hy)
    have big : 2 ≤ exp (440*x) := by linarith [Real.add_one_le_exp (440*x)]
    exact False.elim ((half_card_lt h.gen big proper).not_ge
      ((minimal W gen).trans (Finset.card_le_card inc)))

end Babai
