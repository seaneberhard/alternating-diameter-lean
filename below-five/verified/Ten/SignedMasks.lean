import Ten.TripleSampling

/-!
# A uniform label, a sign and two masks

Each factor has a symmetric law whenever the mask does. The left and
right masks in different factors are kept independent.
-/

open Real Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Three
open Ten.Coupon

variable {G U I : Type*} [Group G] [Fintype G] [Fintype U] [Nonempty U] [Fintype I]
    {p : Law I} {F : I → U → G} {μ : Law G}

def coin : Law Bool where
  w _ := 1/2
  nn _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

def signed (f : U → G) (s : Bool) (u : U) := if s then f u else (f u)⁻¹

def symSample (f : U → G) : Law G := (avg fun u => point (f u)).evenPart

theorem drawSign (f : U → G) : Draw coin (signed f) (symSample f) := by
  intro a
  let q := avg fun u => point (f u)
  have hp : (Fintype.card U:ℝ) ≠ 0 := by positivity
  have rev := q.mean_rev a
  simp only [Law.rev] at rev
  rw [Fintype.sum_bool]
  simp only [coin,signed,↓reduceIte,Bool.false_eq_true,symSample,Law.evenPart,div_mul_eq_mul_div,
    add_mul,← sum_div,sum_add_distrib]
  unfold q at rev
  rw [rev]
  simp only [avgMean,pointMean]
  field_simp

omit [Group G] in
theorem plain (σ : Law G) : Draw σ (fun g (_ : Unit) => g) σ := by
  intro f
  simp

omit [Nonempty U] in
theorem Draw.mask (h : Draw p F μ) (σ : Law G) :
    Draw (pair σ (pair p σ))
      (fun i u => i.1 * (F i.2.1 u * i.2.2)) (σ.prod (μ.prod σ)) := by
  intro f
  have e := ((plain σ).prod (h.prod (plain σ))) f
  simpa only [join,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_unit,
    Fintype.sum_unique,mul_one,one_mul] using e

abbrev Index (G : Type*) := G × Bool × G

def masks (σ : Law G) := pair σ (pair coin σ)
def factor (f : U → G) (i : Index G) (u : U) := i.1 * (signed f i.2.1 u * i.2.2)

def masked (f : U → G) (σ : Law G) : Law G := σ.prod ((symSample f).prod σ)

theorem maskDraw (f : U → G) (σ : Law G) : Draw (masks σ) (factor f) (masked f σ) :=
  (drawSign f).mask σ

theorem maskSym (f : U → G) {σ : Law G} (s : σ.rev = σ) :
    (masked f σ).rev = masked f σ := by
  rw [masked,Law.reverseOrder,Law.reverseOrder,s,symSample,Law.evenSym,assoc]

end Ten.Three
end

/-!
## Reduction of the three-factor estimate to the pattern tests

This statement includes the cost of both extra masks and the loss
in conditioning. The incidence tests may depend on the middle label,
with no dependence on the two outer labels.
-/

open Real Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G U E : Type*} [Group G] [Fintype G] [Fintype U] [Nonempty U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : Acting G E} {ξ : E}
    {σ : Law G} {f : U → G} {H : ℝ}

omit [Nonempty U] [Fintype U] in
theorem maskRadius {d : Law.Gauge G}
    (small : σ.inside d (0.00005*H)) (rad : ∀ u, d.dist (f u) ≤ H) :
    Bounded (masks σ) (factor f) d (1.0001*H) := by
  rintro ⟨g,s,h⟩ w u
  change 0 < σ.w g*(coin.w s*σ.w h) at w
  have a := small g (left_ne_zero_of_mul w.ne')
  have b := small h (right_ne_zero_of_mul (right_ne_zero_of_mul w.ne'))
  have c : d.dist (signed f s u) ≤ H := by
    cases s <;> simp [signed,d.rev,rad]
  change d.dist (g*(signed f s u*h)) ≤ _
  linarith only [a,b,c,d.triangle g (signed f s u*h),d.triangle (signed f s u) h]

theorem fromMasks (hh : 0 < H) (sym : σ.rev = σ)
    (small : σ.inside (a.gauge ξ) (0.00005*H))
    (rad : ∀ u, (a.gauge ξ).dist (f u) ≤ H)
    (P : Triple (Index G) → U → Prop)
    (prob : ∀ v, 0.9999 ≤ ∑ i, (tripleLaw (masks σ)).w i * (if P i v then (1:ℝ) else 0))
    (test : ∀ i, 0 < (tripleLaw (masks σ)).w i →
      Patterns (word (factor f) i) (retained P i)) :
    GoodLaw a ξ H (Fintype.card U) :=
  drawThree hh (maskDraw f σ) (maskSym f sym) (maskRadius small rad) P prob test

end Ten.Three
end

/-!
## Paying for the three-factor law

A large elementary abelian coset gives more than n to the power Zt/3
labels. The margin 0.001 in the coset exponent absorbs the factor
ten million, uniformly over all positive lengths.
-/

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Interval.Row
open Ten.Centres Ten.Involution Ten.Three

variable {p : Plan} (r : Row p) {n t : ℕ} {m W : ℝ}

theorem absorb (hn : 1 ≤ (n:ℝ)) (ht : 0 < t) (room : 10^7 ≤ (n:ℝ)^(0.001:ℝ))
    (big : (n:ℝ)^((r.Z/3)*t) ≤ m) :
    10^7/m^2 ≤ (n:ℝ)^(-(p.G*t)) := by
  have hp := zero_lt_one.trans_le hn
  have mp := (rpow_pos_of_pos hp _).trans_le big
  have e : (1:ℝ) ≤ t := by exact_mod_cast ht
  have bound : p.G ≤ 2*r.Z/3-0.001 := r.exponent
  rw [div_le_iff₀ (by positivity)]
  refine le_trans room (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (rpow_nonneg hp.le _) big 2) (rpow_nonneg hp.le _)))
  rw [pow_two,← rpow_add hp,← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hn
  linarith only [e,mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) t)]

variable {H : Subgroup (Perm (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Acting H E) (ξ : E)

theorem supplyThree (hn : 1 ≤ (n:ℝ)) (ht : 0 < t) (room : 10^7 ≤ (n:ℝ)^(0.001:ℝ))
    (big : (n:ℝ)^((r.Z/3)*t) ≤ m)
    (got : GoodLaw a ξ (r.R*W) m) : r.Supply a ξ t W := by
  obtain ⟨B,pay,bound,short⟩ := got
  have le := r.absorb hn ht room big
  refine ⟨B,by rwa [mul_assoc],?_,by rwa [mul_assoc]⟩
  exact fun x J sq cm => (bound x J sq cm).trans le

theorem radPos : 0 < r.R := by
  have a := (sqRadiusPos (ds:=r.ds) (b:=r.b) p.lowerF).trans_le r.cost
  exact lt_of_le_of_ne r.pos (fun eq => by rw [← eq] at a; norm_num at a)

end Ten.Interval.Row
end

#print axioms Ten.Three.maskDraw
#print axioms Ten.Three.maskSym
#print axioms Ten.Three.fromMasks
#print axioms Ten.Interval.Row.supplyThree
