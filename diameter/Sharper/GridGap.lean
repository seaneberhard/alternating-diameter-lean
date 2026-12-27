import GridLimit
import JoinStep
import ClipCost

/-! Four or more inputs suffice for the grid. With fewer inputs, either
clipping preserves the energy or joining increases the arity. -/
noncomputable section
open Real Filter Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.GridGap
open Core

def Strong (P : Type) [Fintype P] [DecidableEq P] (C m : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {S B : Finset (A n)}
    {μ : Babai.Law B} {X : Arr P n} {R : ℝ},
    NeedsMixing S → 0 ≤ R → 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2) →
    (n:ℝ)^(252/1000:ℝ) ≤ volume S R → μ.Mixes (Tuples n 2) (precision n 2) →
    lines X C → m ≤ mass X - centre X → centre X ≤ m/4 →
    (words S R).ex (err X) + μ.mean (err X) ≤ ε → False

variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P] {C m : ℝ}

theorem base (hq : 4 ≤ Fintype.card P) (hc : 1 ≤ C) (hm : 0 < m)
    (hm1 : m ≤ 1) : Strong P C m := by
  have cp := zero_lt_one.trans_le hc
  have v : 0 < m^2 / (10^6*C) := by positivity
  refine ⟨_, half_pos v, ?_⟩
  filter_upwards [GridLimit.test (P:=P) (by omega) hc hm hm1] with n test
  intro _ S B μ X R far hr short big mix line low _ cost
  have h := test far hr short big mix line low (Or.inr hq)
  exact (not_le_of_gt (half_lt_self v)) (h.trans cost)

theorem drop (c : P) (hq : 2 ≤ Fintype.card P) (hc : 1 ≤ C) (hm : 0 < m)
    (hm1 : m ≤ 1) (next : Strong (Branch c) (C^2) ((m/16)^2/4)) :
    Strong P C m := by
  obtain ⟨ε, he, deep⟩ := next
  have cp := zero_lt_one.trans_le hc
  have v : 0 < (m/2)^2 / (10^6*C) := by positivity
  refine ⟨_, lt_min (half_pos v) (JoinStep.budget_pos (show 0 < m/16 by positivity) hc he), ?_⟩
  filter_upwards [GridLimit.test hq hc (half_pos hm) ((half_lt_self hm).le.trans hm1),
    deep, eventually_room, GridPrice.sparse_ratio C (show (0:ℝ)<1/2 by norm_num),
    GridPrice.sparse_price C (show 0 < (m / 16)^2 / 4 / 4 by positivity)]
    with n test more_test hn hs hc'
  intro _ S B μ X R far hr short big mix line low cen cost
  let τ := (n:ℝ)^(-(499/1000:ℝ))
  have ht : 0 < τ := rpow_pos_of_pos hn.pos _
  rcases le_total (m/16) (weight (ker X τ)) with hw|hw
  · obtain ⟨line',low',cen',cost'⟩ :=
      JoinStep.join_step hn mix c (by positivity) hc he ht line hw hs
        (cost.trans (min_le_right _ _))
    exact more_test far hr short big mix line' low' (cen'.trans hc') cost'
  · have low' : m/2 ≤ mass (cap X τ) - centre (cap X τ) := by
      linarith only [hm, hw, cen, low, ClipCost.cap_centre X ht, ClipCost.mass_eq X ht]
    have h := test far hr short big mix (ClipCost.cap_lines line ht) low'
      (Or.inl (ClipCost.cap_sq X ht))
    have cheaper : (words S R).ex (err (cap X τ)) + μ.mean (err (cap X τ)) ≤
        (words S R).ex (err X) + μ.mean (err X) :=
      add_le_add (Law.ex_mono _ (ClipCost.cap_err X τ))
        (μ.mono fun u _ => ClipCost.cap_err X τ u)
    exact (not_le_of_gt (half_lt_self v)) (h.trans (cheaper.trans (cost.trans (min_le_left _ _))))

omit [Nonempty P] in
theorem arity (c : P) : Fintype.card (Branch c) = Fintype.card P + (Fintype.card P - 1) := by
  unfold Branch Rest
  rw [Fintype.card_sum, Fintype.card_subtype_compl (fun i : P => i = c)]
  simp

theorem strong (hq : 2 ≤ Fintype.card P) (hc : 1 ≤ C) (hm : 0 < m)
    (hm1 : m ≤ 1) : Strong P C m := by
  classical
  let c := Classical.arbitrary P
  let d : Branch c := Sum.inl c
  have plus : 3 ≤ Fintype.card (Branch c) := by rw [arity]; omega
  have more : 4 ≤ Fintype.card (Branch d) := by rw [arity]; omega
  have sm (u : ℝ) (hu : 0 < u) (h : u ≤ 1) : (u/16)^2/4 ≤ 1 := by
    have w := pow_le_pow_left₀ (show 0 ≤ u/16 by positivity)
      (show u/16 ≤ 1 by linarith only [h]) 2
    linarith only [w]
  have hc' : 1 ≤ C^2 := one_le_pow₀ hc
  have hm' := sm m hm hm1
  apply drop c hq hc hm hm1
  apply drop d (by omega) hc' (by positivity) hm'
  exact base more (one_le_pow₀ hc') (by positivity) (sm _ (by positivity) hm')

end Diameter250.Faster.Independent.GridGap
end
