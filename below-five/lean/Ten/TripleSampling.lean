import Ten.TripleCounting

/-!
# Independent choices of labelled elements

First an index is drawn from a finite law. A label is then drawn
uniformly. Independence is used between draws and between the index
and its label. The label set may have arbitrary multiplicities.
-/

open Real Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Three
open Ten.Coupon

variable {G I J U V : Type*} [Fintype G] [Fintype I] [Fintype J] [Fintype U] [Fintype V]

def pair (p : Law I) (q : Law J) : Law (I × J) where
  w x := p.w x.1 * q.w x.2
  nn x := mul_nonneg (p.nn _) (q.nn _)
  total := by rw [Fintype.sum_prod_type];simp only [← mul_sum,q.total,mul_one,p.total]

def Draw (p : Law I) (F : I → U → G) (μ : Law G) : Prop :=
  ∀ f : G → ℝ, ∑ i, p.w i * ∑ u, f (F i u) = (Fintype.card U:ℝ)*∑ g, μ.w g*f g

variable [Group G] {p : Law I} {q : Law J} {F : I → U → G} {A : J → V → G}
    {μ ν : Law G}

def join (F : I → U → G) (A : J → V → G) (i : I × J) (u : U × V) :=
  F i.1 u.1 * A i.2 u.2

theorem Draw.prod (h : Draw p F μ) (k : Draw q A ν) :
    Draw (pair p q) (join F A) (μ.prod ν) := by
  intro f
  have inner (i : I) :
      (∑ j, p.w i*q.w j*∑ x : U × V, f (F i x.1 * A j x.2)) =
        (Fintype.card V:ℝ)*(p.w i*∑ u, ∑ g, ν.w g * f (F i u*g)) := by
    simp only [Fintype.sum_prod_type,mul_assoc,← mul_sum]
    have e : (∑ j, q.w j * ∑ u, ∑ v, f (F i u * A j v)) =
        ∑ u, ∑ j, q.w j * ∑ v, f (F i u * A j v) := by
      simp only [mul_sum]
      rw [sum_comm]
    rw [e]
    have kv (u : U) := k (fun g => f (F i u * g))
    simp_rw [kv]
    rw [← mul_sum,mul_left_comm]
  rw [Fintype.sum_prod_type,Law.mean_prod,Fintype.card_prod,Nat.cast_mul]
  simp only [pair,join,inner,← mul_sum]
  rw [h (fun g => ∑ y, ν.w y*f (g*y))]
  ring

def tripleLaw (p : Law I) : Law (Triple I) := pair p (pair p p)

def word (F : I → U → G) := join F (join F F)

theorem Draw.triples (h : Draw p F μ) (f : G → ℝ) :
    (∑ i, (tripleLaw p).w i * ∑ x, f (word F i x)) =
      (Fintype.card U:ℝ)^3 * ∑ g, (μ.power 3).w g*f g := by
  have e : μ.power 3 = μ.prod (μ.prod μ) := by
    change μ.prod (μ.prod (μ.prod (Law.unitLaw G))) = _
    rw [unitRight]
  rw [e]
  have z := (h.prod (h.prod h)) f
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul] at z
  refine z.trans ?_
  congr 1
  ring

end Ten.Three
end

/-!
## Retaining the middle position

The probability of rejection may be bounded separately for each
fixed middle label. There is no need to control the largest
conditional rejection probability after exposing the indices.
-/

open Real Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Three

variable {I U : Type*} [Fintype I] [Fintype U]

def retained (P : I → U → Prop) (i : I) : Finset (Triple U) :=
  univ.filter fun x => P i (second x)

omit [Fintype I] in
theorem retainedCount (P : I → U → Prop) (i : I) :
    ((retained P i).card:ℝ) =
      (Fintype.card U:ℝ)^2 * ∑ v, if P i v then (1:ℝ) else 0 := by
  rw [retained,← Finset.sum_boole]
  simp only [Triple,Fintype.sum_prod_type]
  change (∑ _ : U, ∑ v : U, ∑ _ : U, if P i v then (1:ℝ) else 0) = _
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  ring

theorem keptMass (p : Law I) (P : I → U → Prop)
    (prob : ∀ v, 0.9999 ≤ ∑ i, p.w i * (if P i v then (1:ℝ) else 0)) :
    0.9999*(Fintype.card U:ℝ)^3 ≤ ∑ i, p.w i * (retained P i).card := by
  have h := sum_le_sum (s:=univ) fun v _ => prob v
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at h
  simp only [← mul_sum] at h
  simp only [retainedCount,mul_left_comm (p.w _) ((Fintype.card U:ℝ)^2),← mul_sum]
  have e := mul_le_mul_of_nonneg_left h (sq_nonneg (Fintype.card U:ℝ))
  exact (show _ = _ from by ring).trans_le e

end Ten.Three
end

/-!
## Three independent draws with middle-label tests

The retained sample may be described by any predicate whose average
holds for each middle label. It suffices to check two incidence
conditions on this sample.
-/

open Real Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G U I E : Type*} [Group G] [Fintype G] [Fintype U] [Nonempty U] [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : Acting G E} {ξ : E}
    {p : Law I} {F : I → U → G} {μ : Law G} {H : ℝ}

def Bounded (p : Law I) (F : I → U → G) (d : Law.Gauge G) (R : ℝ) :=
  ∀ i, 0 < p.w i → ∀ u, d.dist (F i u) ≤ R

theorem Draw.inside (h : Draw p F μ) {d : Law.Gauge G} {R : ℝ}
    (b : Bounded p F d R) : μ.inside d R := by
  intro g hg
  by_contra! bad
  let f : G → ℝ := fun y => if g = y then 1 else 0
  have e (i : I) : p.w i * ∑ u, f (F i u) = 0 := by
    rcases (p.nn i).eq_or_lt with w|w
    · rw [← w,zero_mul]
    · refine mul_eq_zero_of_right _ (sum_eq_zero ?_)
      intro u _
      dsimp only [f]
      split
      · rename_i eq
        exact (bad.not_ge (eq.symm ▸ b i w u)).elim
      · rfl
  have q := h f
  simp only [e,sum_const_zero] at q
  have s : (∑ x, μ.w x*f x) = μ.w g := by simp [f]
  rw [s] at q
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hg) q.symm

theorem drawThree (hh : 0 < H) (h : Draw p F μ) (sym : μ.rev = μ)
    (b : Bounded p F (a.gauge ξ) (1.0001*H)) (P : Triple I → U → Prop)
    (prob : ∀ v, 0.9999 ≤ ∑ i, (tripleLaw p).w i * (if P i v then (1:ℝ) else 0))
    (test : ∀ i, 0 < (tripleLaw p).w i → Patterns (word F i) (retained P i)) :
    GoodLaw a ξ H (Fintype.card U) := by
  refine extract a ξ hh μ sym (h.inside b) (tripleLaw p) (word F) (retained P)
    h.triples ?_ test (keptMass _ P prob)
  rintro ⟨i,j,k⟩ w ⟨u,v,z⟩ _
  change 0 < p.w i*(p.w j*p.w k) at w
  have i' := (p.nn i).lt_of_ne (left_ne_zero_of_mul w.ne').symm
  have jk := right_ne_zero_of_mul w.ne'
  have j' := (p.nn j).lt_of_ne (left_ne_zero_of_mul jk).symm
  have k' := (p.nn k).lt_of_ne (right_ne_zero_of_mul jk).symm
  change (a.gauge ξ).dist (F i u*(F j v*F k z)) ≤ _
  linarith only [hh,b i i' u,b j j' v,b k k' z,(a.gauge ξ).triangle (F j v) (F k z),
    (a.gauge ξ).triangle (F i u) (F j v*F k z)]

end Ten.Three
end

#print axioms Ten.Three.Draw.triples
#print axioms Ten.Three.keptMass
#print axioms Ten.Three.drawThree
