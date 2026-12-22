import Reduction.ReadDistance
import Reduction.ReadPlainArena
import Reduction.ReadPlainSlice

/-! Section 3, concentration and transport for arbitrary permutations.
Use the ball of radius 3r itself as the marking in the truncated distance.
Changing generators at the end charges the actual word length even when
3r is not integral. No transitivity of the marking is assumed. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain
open Classical
open Slot (Listing move flat flat_point)

variable {n t k j N D : ℕ} {H L r s ε : ℝ} {S : Finset (Perms n)}
  {X Y : Listing n t} {w : Perms n} {x y z : Tuples n t}

def Joins (S : Finset (Perms n)) (r : ℝ) (x y : Tuples n t) :=
  ∃ g ∈ ball S r, g • x = y

lemma Joins.symm (h : Joins S r x y) : Joins S r y x := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨g⁻¹,mem_ball_inv hg,inv_smul_smul g _⟩

lemma Joins.trans (h : Joins S r x y) (a : Joins S s y z) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Joins S (r+s) x z := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := a
  rw [add_comm]
  exact ⟨u*g,mem_ball_mul hs hr hu hg,mul_smul _ _ _⟩

/-- The cap is attained even when the second list is unreachable. -/
def Arrive (S : Finset (Perms n)) (r : ℝ) (N : ℕ) (X Y : Listing n t) (i : ℕ) :=
  i = N ∨ ∃ w ∈ ball (ball S (3*r)) (i:ℝ), move w X = Y

lemma arrive_exists (S : Finset (Perms n)) (r : ℝ) (N : ℕ) (X Y : Listing n t) :
    ∃ i, Arrive S r N X Y i := ⟨N,.inl rfl⟩

def steps (S : Finset (Perms n)) (r : ℝ) (N : ℕ) (X Y : Listing n t) :=
  Nat.find (arrive_exists S r N X Y)

lemma steps_cap : steps S r N X Y ≤ N :=
  Nat.find_min' (arrive_exists S r N X Y) (.inl rfl)

lemma steps_self : steps S r N X X = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (arrive_exists S r N X X)
    (show Arrive S r N X X 0 from .inr ⟨1,one_ball _ _,rfl⟩))

lemma steps_go (hr : 0 ≤ r) (h : steps S r N X Y < N) :
    ∃ w ∈ ball S ((N:ℝ)*(3*r)), move w X = Y := by
  rcases Nat.find_spec (arrive_exists S r N X Y) with e | ⟨w,hw,d⟩
  · exact (h.ne e).elim
  have hs : w ∈ ball (ball S (3*r)) (N:ℝ) := ball_mono (Nat.cast_le.mpr h.le) hw
  refine ⟨w,?_,d⟩
  rw [mul_comm]
  exact Vtlean.NonVN.transport (T:=S) (MonoidHom.id (Perms n))
    (by positivity : 0 ≤ 3*r) (by positivity) (fun _ hx => hx) hs

lemma steps_move (_hr : 0 ≤ r) (hw : w ∈ ball S (3*r)) :
    steps S r N X (move w Y) ≤ steps S r N X Y + 1 := by
  rcases Nat.find_spec (arrive_exists S r N X Y) with e | ⟨v,hv,d⟩
  · exact steps_cap.trans ((le_of_eq e.symm).trans (Nat.le_succ _))
  apply Nat.find_min' (arrive_exists S r N X (move w Y))
  refine .inr ⟨w*v,?_,?_⟩
  · rw [Nat.cast_add,Nat.cast_one,add_comm]
    exact mem_ball_mul zero_le_one (by positivity) (subset_ball le_rfl hw) hv
  exact congrArg (move w) d

lemma steps_change (hr : 0 ≤ r) (hw : w ∈ ball S (3*r)) :
    |(steps S r N X Y:ℝ) - steps S r N X (move w Y)| ≤ 1 := by
  have m := steps_move (N:=N) (X:=X) (Y:=move w Y) hr (mem_ball_inv hw)
  have e : move (w⁻¹) (move w Y) = Y := by
    funext i
    exact w.symm_apply_apply _
  rw [e] at m
  have d := steps_move (N:=N) (X:=X) (Y:=Y) hr hw
  have b := (Nat.cast_le (α:=ℝ)).mpr d
  have c := (Nat.cast_le (α:=ℝ)).mpr m
  push_cast at b c
  exact abs_le.mpr ⟨by linarith only [b],by linarith only [c]⟩

lemma joins_of_steps (hr : 0 ≤ r) (h : steps S r D x y < D) :
    Joins S (D*(3*r)) x y := by
  obtain ⟨v,hv,e⟩ := steps_go hr h
  exact ⟨v,hv,Function.Embedding.ext (fun i => congrFun e i)⟩

variable [Nonempty (Tuples n t)]

/-- Normalise the exponential on injective tuples. A point with density
above exp(-H) must have distance strictly less than the cut-off. -/
lemma distance_density_exact (hn : 0 < (n:ℝ)) (hr : 0 ≤ r) (he : 0 ≤ ε)
    (price : (t:ℝ)*log (n:ℝ) + H ≤ ε * (D:ℝ)) (x : Tuples n t) :
    ∃ f : Tuples n t → ℝ, Admissible S r ε f ∧
      ∀ y, exp (-H) < f y → steps S r D x y < D := by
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
    change exp (-ε*(steps S r D x (move w y):ℝ)) ≤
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
  exact dist

lemma distance_density (hn : 0 < (n:ℝ)) (hr : 0 ≤ r) (he : 0 ≤ ε)
    (price : (t:ℝ)*log (n:ℝ) + H ≤ ε * (D:ℝ)) (x : Tuples n t) :
    ∃ f : Tuples n t → ℝ, Admissible S r ε f ∧
      ∀ y, exp (-H) < f y → Joins S (D*(3*r)) x y := by
  obtain ⟨f,hf,reach⟩ := distance_density_exact (S:=S) hn hr he price x
  exact ⟨f,hf,fun y hy => joins_of_steps hr (reach y hy)⟩

/-- More than half of all injective tuples are strictly inside the
truncated ball. On its complement 1 ≤ exp(-H) + |f-1| pointwise. -/
lemma distance_majority (hn : 0 < (n:ℝ)) (hr : 0 ≤ r) (hh : 10000 ≤ H)
    (he : 0 ≤ ε) (price : (t:ℝ)*log (n:ℝ) + H ≤ ε*(D:ℝ))
    (l1 : ∀ f : Tuples n t → ℝ, Admissible S r ε f →
      (flat (Tuples n t)).mean (fun y => |f y - 1|) ≤ exp (-19*H))
    (x : Tuples n t) :
    (flat (Tuples n t)).prob (fun y => ¬ steps S r D x y < D) < 1/2 := by
  obtain ⟨f,hf,reach⟩ := distance_density_exact (S:=S) hn hr he price x
  let μ := flat (Tuples n t)
  have bound : μ.prob (fun y => ¬ steps S r D x y < D) ≤
      μ.mean (fun y => exp (-H) + |f y - 1|) := by
    apply μ.mono
    intro y _
    by_cases h : steps S r D x y < D
    · rw [bit_no (not_not.mpr h)]
      exact add_nonneg (exp_pos _).le (abs_nonneg _)
    rw [bit_yes h]
    have sm : f y ≤ exp (-H) := le_of_not_gt (mt (reach y) h)
    linarith only [sm, neg_le_abs (f y - 1)]
  rw [μ.mean_add,μ.const] at bound
  refine bound.trans_lt ((add_le_add le_rfl (l1 f hf)).trans_lt ?_)
  have e : 4 < exp H := by linarith only [add_one_le_exp H,hh]
  have q : exp (-H) < 1/4 := by
    rw [exp_neg,←one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) e
  have d := exp_le_exp.mpr (show -19*H ≤ -H by linarith only [hh])
  linarith only [q,d]

/-- Two strict majorities intersect. Reverse the second word to pass
from one centre to the other, paying 6Dr in the original generators. -/
lemma distance_join (hn : 0 < (n:ℝ)) (hr : 0 ≤ r) (hh : 10000 ≤ H)
    (he : 0 ≤ ε) (price : (t:ℝ)*log (n:ℝ) + H ≤ ε*(D:ℝ))
    (l1 : ∀ f : Tuples n t → ℝ, Admissible S r ε f →
      (flat (Tuples n t)).mean (fun y => |f y - 1|) ≤ exp (-19*H))
    (x y : Tuples n t) : Joins S (6*(D:ℝ)*r) x y := by
  let μ := flat (Tuples n t)
  let near (u v : Tuples n t) := steps S r D u v < D
  have more (u : Tuples n t) : μ.prob (fun v => ¬near u v) < 1/2 :=
    distance_majority hn hr hh he price l1 u
  rw [show 6*(D:ℝ)*r = D*(3*r) + D*(3*r) by ring]
  by_contra h
  have sub : μ.prob (near x) ≤ μ.prob (fun v => ¬near y v) := by
    apply μ.prob_mono
    intro v _ hx hy
    exact h ((joins_of_steps (S:=S) (D:=D) (x:=x) (y:=v) hr hx).trans
      (joins_of_steps (S:=S) (D:=D) (x:=y) (y:=v) hr hy).symm (by positivity) (by positivity))
  have a := more x
  rw [μ.complement] at a
  linarith only [a,sub,more y]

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

#print axioms distance_transport
#print axioms transport_of_noConcentration
end Babai.Alt.Reading.Plain
end

