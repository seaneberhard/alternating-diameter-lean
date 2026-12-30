import Ten.PeriodClasses

/-!
# The uniform law or a large coset

Every law on a ball has an energy bound coming from its support.
For the uniform law failure of the coset bound gives a large subset
of a single translate of an elementary abelian two-group.
-/

open Real Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Centres
open Ten.Involution

variable {G E : Type*} [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Finset G} {r : ℝ} {a : Acting G E} {ξ : E}

def flat (S : Finset G) (e : S.Nonempty) : Law G where
  w g := if g ∈ S then 1/(S.card:ℝ) else 0
  nn _ := by split <;> positivity
  total := by
    have h : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr e)
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one_div,
      div_self h.ne']

theorem rmsInside {p : Law G} (h : p.inside (a.gauge ξ) r) : a.rmsSq ξ p ≤ r^2 := by
  have b (g : G) : p.w g * (a.gauge ξ).dist g ^ 2 ≤ p.w g * r^2 := by
    by_cases z : p.w g = 0
    · simp [z]
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (h g z) 2) (p.nn _)
  exact (sum_le_sum fun g (_ : g ∈ (univ : Finset G)) => b g).trans_eq
    (by rw [← sum_mul,p.total,one_mul])

theorem flatInside {n : ℕ} {H : Subgroup (Perm (Fin n))} {a : Acting H E}
    (e : (zone a ξ r).Nonempty) :
    (flat _ e).inside (a.gauge ξ) r := by
  intro g hg
  by_contra! h
  have b : g ∉ zone a ξ r := fun u => (not_le.mpr h) (mem_filter.mp u).2
  exact hg (ite_eq_right b)

def LargeCube (S : Finset G) (L : ℝ) : Prop :=
  ∃ J : Subgroup G, (∀ u ∈ J, u^2=1) ∧ (∀ u ∈ J, ∀ v ∈ J, Commute u v) ∧ Thick S J L

theorem flatOrCube (e : S.Nonempty) {A L : ℝ} (b : L ≤ A*S.card) :
    cosetBound (flat S e).w A ∨ LargeCube S L := by
  by_cases q : cosetBound (flat S e).w A
  · exact .inl q
  unfold cosetBound at q
  push Not at q
  obtain ⟨x,J,sq,comm,big⟩ := q
  let U := (univ.filter fun u : G => x⁻¹*u ∈ J) ∩ S
  have hs : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr e)
  have more : L < (U.card:ℝ) := by
    change A < ∑ g : G with x⁻¹*g ∈ J, if g ∈ S then 1/(S.card:ℝ) else 0 at big
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one_div,lt_div_iff₀ hs] at big
    exact b.trans_lt big
  have sub : U ⊆ S := inter_subset_right
  exact .inr ⟨J,sq,comm,(translate x more (fun u hu => (mem_filter.mp
    (mem_inter.mp hu).1).2)).expand sub⟩

end Ten.Centres
end

/-!
## One row of delays for an interval

The row retains the two margins from the calculation. The energy
coefficient must cover the displacement cost 1.733 R, and the coset
exponent must be no larger than two thirds of the target minus 0.001.
No condition on numerical rows outside this one interval is needed.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Interval
open Ten.Centres Ten.Involution

structure Row (p : Plan) where
  ds : List ℕ
  b : ℕ
  R : ℝ
  pos : 0 ≤ R
  small : R ≤ 10^5
  len : ds.length ≤ 96
  weighted : 1 ≤ target p.K b ds
  bottom : b ≤ p.D
  delays : ∀ d ∈ ds, d ≤ p.D
  cost : sqRadius p.F b ds ≤ R^2
  short : p.m+p.k ≤ 20000
  price : 1.733*R ≤ p.f
  exponent : p.G ≤ 2*target p.K b ds/3-0.001

namespace Row
variable {p : Plan} (r : Row p)

def Z := target p.K r.b r.ds
def δ := tol p.F r.R p.D
def J := ⌈1/r.δ⌉₊

theorem positive : 0 < r.δ := tolPos p.lowerF
theorem atLeast : 0 < r.J := Nat.ceil_pos.mpr (one_div_pos.mpr r.positive)

theorem few : 1/(r.J:ℝ) ≤ r.δ := by
  have jp : 0 < (r.J:ℝ) := Nat.cast_pos.mpr r.atLeast
  rw [div_le_iff₀ jp,mul_comm]
  exact (div_le_iff₀ r.positive).mp (Nat.le_ceil (1/r.δ))

theorem fixedRadius {W : ℝ} (hw : 0 < W) :
    2*((p.m+p.k:ℕ):ℝ)*(3.01*r.R*W+10^5*W) ≤ 10^15*W := by
  have a : (↑(p.m+p.k:ℕ):ℝ) ≤ 20000 := by exact_mod_cast r.short
  have b := r.small
  have c := r.pos
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  linarith only [mul_le_mul_of_nonneg_right b hw.le,hw]

theorem volumeCap {n t : ℕ} (hn : 1 ≤ (n:ℝ)) {m : ℕ}
    (size : (n:ℝ)^(r.Z*t) ≤ m) :
    (n:ℝ)^((r.Z/3)*t) ≤ (n:ℝ)^(-(p.G*t))*m := by
  have hp := zero_lt_one.trans_le hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left size (by positivity))
  rw [← rpow_add hp]
  have a : p.G ≤ 2*r.Z/3-0.001 := r.exponent
  apply rpow_le_rpow_of_exponent_le hn
  linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α:=ℝ) t),
    Nat.cast_nonneg (α:=ℝ) t]

end Row
end Ten.Interval
end

/-!
## A fixed-letter test and two possible sources of the new law

The uniform law costs at most R W. When a coset is large, any law
with the three indicated bounds suffices. Symmetry is unnecessary
because the block proof already takes the average with the inverse.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Interval
open Ten.Centres Ten.Involution

variable {n t : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)
    {W : ℝ} {p : Plan}

def Hit (β W : ℝ) :=
  ∃ g : H, (a.gauge ξ).dist g ≤ 10^15*W ∧ g^2 ≠ 1 ∧ (n:ℝ)^β < fixedCount (Fin n) g

namespace Row
variable (r : Row p)

def Supply (t : ℕ) (W : ℝ) : Prop :=
  ∃ B : Law H, a.rmsSq ξ B ≤ (1.733*r.R*W)^2 ∧
    cosetBound B.w ((n:ℝ)^(-(p.G*t))) ∧ B.inside (a.gauge ξ) (3.01*r.R*W)

theorem input (hw : 0 < W) (test : ¬Hit a ξ p.β W)
    (source : r.Supply a ξ t W) : p.Input a ξ t (W^2) := by
  obtain ⟨B,pay,bound,rad⟩ := source
  have hr := r.pos
  refine ⟨B,_,by positivity,?_,bound,rad,?_⟩
  · rw [← mul_pow]
    exact pay.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right r.price hw.le) _)
  intro g low ns
  rw [sqrt_sq hw.le] at low
  exact le_of_not_gt fun big => test ⟨g,low.trans (r.fixedRadius hw),ns,big⟩

theorem uniformOrCube (hn : 1 ≤ (n:ℝ)) (hw : 0 < W)
    (size : (n:ℝ)^(r.Z*t) ≤ (zone a ξ (r.R*W)).card) :
    r.Supply a ξ t W ∨ LargeCube (zone a ξ (r.R*W)) ((n:ℝ)^((r.Z/3)*t)) := by
  have hp := zero_lt_one.trans_le hn
  have hr := r.pos
  have ne : (zone a ξ (r.R*W)).Nonempty := by
    apply card_pos.mp
    exact Nat.cast_pos.mp ((rpow_pos_of_pos hp _).trans_le size)
  rcases flatOrCube ne (r.volumeCap hn size) with bound|cube
  · have inside := flatInside ne
    refine .inl ⟨_,(rmsInside inside).trans ?_,bound,?_⟩
    · exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr (by norm_num)) hw.le) _
    · intro g hg
      exact (inside g hg).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr (by norm_num)) hw.le)
  exact .inr cube

end Row
end Ten.Interval
end

#print axioms Ten.Centres.rmsInside
#print axioms Ten.Centres.flatOrCube
#print axioms Ten.Interval.Row.fixedRadius
#print axioms Ten.Interval.Row.volumeCap
#print axioms Ten.Interval.Row.input
#print axioms Ten.Interval.Row.uniformOrCube
