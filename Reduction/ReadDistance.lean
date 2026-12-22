import Reduction.ReadDensity

/-! Section 3. A truncated exponential of the word distance is an admissible
density. Small mean deviation forces the high-density regions of any two
centres to meet. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Slot

variable {n t k j D : ℕ} {H L r ε : ℝ} {S : Finset (A n)}

def distanceCap (H L : ℝ) := ⌈exp (600*H) * L^110⌉₊

/-- The cost at the cut-off exceeds the logarithm of the number of tuples
by at least H, even including the loss from j extra letters. -/
lemma distance_price (hh : 10000 ≤ H) (hl : 1 ≤ L)
    (hj : (j:ℝ) ≤ H) (ht : ((k+j:ℕ):ℝ) ≤ exp (H/10)) :
    ((k+j:ℕ):ℝ)*L + H ≤ levelEta k (k+j) H L * (distanceCap H L:ℝ) := by
  have hp : 0 ≤ H := by linarith only [hh]
  have lp : 0 < L := zero_lt_one.trans_le hl
  have four : (4:ℝ)^j ≤ exp (3*H) := by
    have e : (4:ℝ) ≤ exp 3 := by linarith only [add_one_le_exp 3]
    have w := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) e j
    rw [← exp_nat_mul] at w
    exact w.trans (exp_le_exp.mpr (by linarith only [hj]))
  have absorb : ((k+j:ℕ):ℝ) + H ≤ exp (97*H) := by
    have a := mul_le_mul_of_nonneg_left (add_one_le_exp (97*H-H/10))
      (exp_pos (H/10)).le
    rw [←exp_add,show H/10 + (97*H-H/10) = 97*H by ring] at a
    have b := mul_le_mul_of_nonneg_left
      (one_le_exp_iff.mpr (show 0 ≤ H/10 by positivity)) hp
    linarith only [ht,hp,a,b]
  have base : ((k+j:ℕ):ℝ)*L + H ≤ exp (97*H)*L^10 := by
    calc
      _ ≤ (((k+j:ℕ):ℝ) + H) * L := by
        rw [add_mul]
        exact add_le_add le_rfl (le_mul_of_one_le_right hp hl)
      _ ≤ exp (97*H) * L := mul_le_mul_of_nonneg_right absorb lp.le
      _ ≤ exp (97*H) * L^10 := mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using pow_le_pow_right₀ hl (by decide : 1 ≤ 10)) (exp_pos _).le
  unfold levelEta distanceCap
  rw [Nat.add_sub_cancel_left]
  refine base.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (Nat.le_ceil (exp (600*H)*L^110)) (by positivity)))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ exp (97*H)*L^10*exp (3*H)*L^100 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left four (by positivity)) (by positivity)
    _ = exp (-500*H)*(exp (600*H)*L^110) := by
      rw [show exp (97*H)*L^10*exp (3*H)*L^100 =
        exp (97*H)*exp (3*H)*L^110 by ring,←mul_assoc (exp (-500*H)),
        ←exp_add,←exp_add,show 97*H+3*H = -500*H+600*H by ring]

/-- The explicit factor charged for this transport step. -/
lemma distanceCap_cost (hh : 10000 ≤ H) (hl : 1 ≤ L) :
    6*(distanceCap H L:ℝ) ≤ exp (601*H + 110*log L) := by
  have hp : 0 ≤ H := by linarith only [hh]
  have lp : 0 < L := zero_lt_one.trans_le hl
  have one : 1 ≤ exp (600*H)*L^110 :=
    one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by positivity)) (one_le_pow₀ hl)
  have cap : (distanceCap H L:ℝ) ≤ exp (600*H)*L^110 + 1 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans one)).le
  have slack : 12 ≤ exp H := by linarith only [add_one_le_exp H,hh]
  calc
    _ ≤ 12*(exp (600*H)*L^110) := by linarith only [one,cap]
    _ ≤ exp H*(exp (600*H)*L^110) := mul_le_mul_of_nonneg_right slack (by positivity)
    _ = exp (601*H + 110*log L) := by
      rw [←mul_assoc,←exp_add,show H+600*H = 601*H by ring,exp_add (601*H),
        show 110*log L = ((110:ℕ):ℝ)*log L by norm_num,exp_nat_mul,exp_log lp]

variable [Nonempty (Tuples n t)]

/-- Normalise the exponential on injective tuples. A point with density
above exp(-H) must have distance strictly less than the cut-off. -/
lemma distance_density (hn : 0 < (n:ℝ)) (hr : 0 ≤ r) (he : 0 ≤ ε)
    (price : (t:ℝ)*log (n:ℝ) + H ≤ ε * (D:ℝ)) (x : Tuples n t) :
    ∃ f : Tuples n t → ℝ, Admissible S r ε f ∧
      ∀ y, exp (-H) < f y → Joins S (D*(3*r)) x y := by
  let μ := flat (Tuples n t)
  let g (y : Tuples n t) := exp (-ε*(steps S r D x y:ℝ))
  have low : (Fintype.card (Tuples n t):ℝ)⁻¹ ≤ μ.mean g := by
    rw [←flat_point x,Law.prob]
    apply Law.mono
    intro y _
    by_cases hy : y = x
    · subst y
      rw [bit_yes rfl]
      simp only [g,steps_self,Nat.cast_zero,mul_zero,exp_zero,le_refl]
    rw [bit_no hy]
    exact (exp_pos _).le
  have cp : 0 < (Fintype.card (Tuples n t):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have mp : 0 < μ.mean g := (inv_pos.mpr cp).trans_le low
  have high : (μ.mean g)⁻¹ ≤ (n:ℝ)^t := by
    have a := inv_anti₀ (inv_pos.mpr cp) low
    rw [inv_inv,tuple_card] at a
    exact a.trans (by exact_mod_cast Nat.descFactorial_le_pow n t)
  refine ⟨fun y => (μ.mean g)⁻¹ * g y,
    ⟨fun y => mul_pos (inv_pos.mpr mp) (exp_pos _),?_,?_⟩,?_⟩
  · change μ.mean (fun y => (μ.mean g)⁻¹ * g y) = 1
    rw [μ.scale,inv_mul_cancel₀ mp.ne']
  · intro w hw y
    rw [mul_left_comm (exp ε)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr mp).le
    have a := (abs_le.mp (steps_change (N:=D) (X:=x) (Y:=y) hr hw)).2
    change exp (-ε*(steps S r D x (move w.val y):ℝ)) ≤
      exp ε * exp (-ε*(steps S r D x y:ℝ))
    rw [←exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left a he])
  intro y hy
  have dist : steps S r D x y < D := by
    by_contra! e
    have eq : steps S r D x y = D := le_antisymm steps_cap e
    apply (not_le_of_gt hy)
    change (μ.mean g)⁻¹ * exp (-ε*(steps S r D x y:ℝ)) ≤ exp (-H)
    rw [eq]
    refine (mul_le_mul_of_nonneg_right high (exp_pos _).le).trans ?_
    rw [←exp_log (pow_pos hn t),log_pow,←exp_add]
    exact exp_le_exp.mpr (by linarith only [price])
  obtain ⟨w,hw,e⟩ := steps_go hr dist
  exact ⟨w,hw,Function.Embedding.ext (fun i => congrFun e i)⟩

/-- Find a common point directly by minimising the sum of deviations.
This gives the two-ball intersection without a separate counting lemma. -/
lemma distance_join (hn : 0 < (n:ℝ)) (hr : 0 ≤ r) (hh : 10000 ≤ H)
    (he : 0 ≤ ε) (price : (t:ℝ)*log (n:ℝ) + H ≤ ε*(D:ℝ))
    (l1 : ∀ f : Tuples n t → ℝ, Admissible S r ε f →
      (flat (Tuples n t)).mean (fun y => |f y - 1|) ≤ exp (-19*H))
    (x y : Tuples n t) : Joins S (6*(D:ℝ)*r) x y := by
  obtain ⟨f,hf,xf⟩ := distance_density (S:=S) hn hr he price x
  obtain ⟨g,hg,yg⟩ := distance_density (S:=S) hn hr he price y
  let μ := flat (Tuples n t)
  obtain ⟨z,_,hz⟩ := μ.choose_le (f:=fun z => |f z-1|+|g z-1|)
    (e:=exp (-19*H)+exp (-19*H)) (by rw [μ.mean_add];exact add_le_add (l1 f hf) (l1 g hg))
  have cost : exp (-H) + (exp (-19*H)+exp (-19*H)) < 1 := by
    have e : 4 < exp H := by linarith only [add_one_le_exp H,hh]
    have q : exp (-H) < 1/4 := by
      rw [exp_neg,←one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) e
    have d := exp_le_exp.mpr (show -19*H ≤ -H by linarith only [hh])
    linarith only [q,d]
  have a := xf z (by linarith only [cost,hz,neg_le_abs (f z-1),abs_nonneg (g z-1)])
  have b := yg z (by linarith only [cost,hz,neg_le_abs (g z-1),abs_nonneg (f z-1)])
  rw [show 6*(D:ℝ)*r = D*(3*r) + D*(3*r) by ring]
  exact a.trans b.symm (by positivity) (by positivity)

variable [Nonempty (Tuples n (k+j))]

theorem distance_transport (hr : 0 ≤ r) (hh : 10000 ≤ H) (hl : 1 ≤ log (n:ℝ))
    (hj : (j:ℝ) ≤ H) (ht : ((k+j:ℕ):ℝ) ≤ exp (H/10))
    (l1 : ∀ f : Tuples n (k+j) → ℝ,
      Admissible S r (levelEta k (k+j) H (log (n:ℝ))) f →
      (flat (Tuples n (k+j))).mean (fun y => |f y - 1|) ≤ exp (-19*H)) :
    Reach S (6*(distanceCap H (log (n:ℝ)):ℝ)*r) (k+j) := by
  have hn : 0 < (n:ℝ) := by
    by_contra! a
    rw [le_antisymm a (Nat.cast_nonneg _),log_zero] at hl
    norm_num at hl
  have lp := zero_lt_one.trans_le hl
  intro x w
  exact distance_join hn hr hh (by unfold levelEta; positivity)
    (distance_price hh hl hj ht) l1 x (w • x)

/-- Only absence of concentration at the final level is needed, provided
the bounded-function variance estimate has already been proved there. -/
theorem transport_of_noConcentration (hr : 0 ≤ r) (hh : 10000 ≤ H)
    (hl : 1 ≤ log (n:ℝ)) (hj : (j:ℝ) ≤ H) (ht : ((k+j:ℕ):ℝ) ≤ exp (H/10))
    (hc : ¬ Concentration S r (levelEta k (k+j) H (log (n:ℝ))) (k+j))
    (vary : ∀ g : Tuples n (k+j) → ℝ, (∀ x, g x ∈ Set.Icc (0:ℝ) 1) →
      (∀ w ∈ ball S (3*r), ∀ x, |g (w • x)-g x| ≤ exp (-200*H)) →
      (flat (Tuples n (k+j))).mean
        (fun x => (g x - (flat (Tuples n (k+j))).mean g)^2) ≤ exp (-100*H)) :
    Reach S (6*(distanceCap H (log (n:ℝ)):ℝ)*r) (k+j) :=
  distance_transport hr hh hl hj ht (noConcentration_L1 hh hl hc vary)

end Babai.Alt.Reading
end
