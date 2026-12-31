import Ten.LabelRatios

/-!
# Two independent relabellings

Expose the outside masks last. A uniform lower bound for the three
tests in this experiment suffices for the three-factor estimate.
The final theorem applies this to the elementary abelian exit of an
interval, leaving the probability estimate explicit.
-/

open Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Three
section

variable {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]

def mean (p : Law I) (f : I → ℝ) := ∑ i, p.w i*f i

theorem meanPair (p : Law I) (q : Law J) (f : I × J → ℝ) :
    mean (pair p q) f = mean p (fun i => mean q (fun j => f (i,j))) := by
  unfold mean
  rw [Fintype.sum_prod_type]
  simp only [pair,mul_assoc,mul_sum]

theorem meanSwap (p : Law I) (q : Law J) (f : I → J → ℝ) :
    mean p (fun i => mean q (f i)) = mean q (fun j => mean p (fun i => f i j)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem meanLower (p : Law I) {c : ℝ} {f : I → ℝ} (h : ∀ i, c ≤ f i) : c ≤ mean p f := by
  have b := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i)
  rwa [← sum_mul,p.total,one_mul] at b

theorem meanLe (p : Law I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    mean p f ≤ mean p g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i)

theorem moveLast (p : Law I) (q : Law J) (f : I → I → J → ℝ) {c : ℝ}
    (h : ∀ j, c ≤ mean p (fun a => mean p (fun b => f a b j))) :
    c ≤ mean p (fun a => mean p (fun b => mean q (f a b))) := by
  have sw (a : I) := meanSwap p q (f a)
  simp_rw [sw]
  rw [meanSwap]
  exact meanLower q h

theorem outerMean (σ : Law G) (f : G → Index G → ℝ) {c : ℝ}
    (h : ∀ (t : Bool) (r : G), c ≤ mean σ (fun a => mean σ (fun b => f a (b,t,r)))) :
    c ≤ mean σ (fun a => mean (masks σ) (f a)) := by
  simp_rw [masks,meanPair σ (pair coin σ)]
  exact moveLast σ (pair coin σ) (fun a b j => f a (b,j)) (fun j => h j.1 j.2)

theorem outside (σ : Law G) (f : Triple (Index G) → ℝ) {c : ℝ}
    (h : ∀ (l : G) (s : Bool) (j : Index G) (t : Bool) (r : G),
      c ≤ mean σ (fun a => mean σ (fun b => f ((l,s,a),j,(b,t,r))))) :
    c ≤ mean (tripleLaw (masks σ)) f := by
  rw [tripleLaw,meanPair]
  rw [masks,meanPair σ (pair coin σ)]
  apply meanLower
  intro l
  rw [meanPair]
  apply meanLower
  intro s
  simp_rw [meanPair (pair σ (pair coin σ)) (pair σ (pair coin σ))]
  rw [meanSwap]
  exact meanLower _ fun j => outerMean σ (fun a k => f ((l,s,a),j,k)) (h l s j)

end

section

variable {G U : Type*} [Group G] [Fintype G] [Fintype U] [Nonempty U]
    {D : G → Prop} {J : Subgroup G} {σ : Law G} {f : U → G}

def chance (P : Prop) : ℝ := if P then 1 else 0

theorem chanceMono {P Q : Prop} (h : P → Q) : chance P ≤ chance Q := by
  unfold chance
  split
  · rename_i t
    simp [h t]
  · split <;> norm_num

def ClearChance (σ : Law G) (D : G → Prop) (J : Subgroup G) : Prop :=
  ∀ l q x r : G, 0.9999 ≤ mean σ fun a => mean σ fun b =>
    chance (Clear D (colour J (a⁻¹*l)) (colour J q) (colour J (x*(b*r))))

omit [Nonempty U] [Fintype U] in
theorem passLabels (x : G) (d : StableD D) (h : Labels D J f)
    (ok : ClearChance σ D J) : Passed σ (fun u => x*f u) := by
  intro v
  apply outside σ (fun i => chance (inspect (factor (fun u => x*f u)) i v))
  intro l s j t r
  refine (ok (if s then 1 else x) (front x j) (shift x f j v)
    (if t then x else 1)).trans ?_
  exact meanLe σ fun a => meanLe σ fun b => chanceMono
    (inspectOfClear h x (l,s,a) j (b,t,r) d v)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Acting G E} {ξ : E} {H : ℝ}

theorem threeFactors (hh : 0 < H) (sym : σ.rev = σ)
    (small : σ.inside (a.gauge ξ) (0.00005*H))
    (x : G) (rad : ∀ u, (a.gauge ξ).dist (x*f u) ≤ H)
    (d : StableD D) (h : Labels D J f) (ok : ClearChance σ D J) :
    GoodLaw a ξ H (Fintype.card U) :=
  fromTests hh sym small rad (passLabels x d h ok)
end

open Ten.Involution Ten.Centres

variable {n : ℕ} {H : Subgroup (Perm (Fin n))} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : Acting H E} {ξ : E} {W : ℝ} {J : Subgroup H}

def admissible (g : H) := g ≠ 1 ∧ (fixedCount (Fin n) g:ℝ) < (n:ℝ)^(0.85:ℝ)

def manyFixed (a : Acting H E) (ξ : E) (W : ℝ) :=
  ∃ g : H, (a.gauge ξ).dist g ≤ 10^15*W ∧ g ≠ 1 ∧ (n:ℝ)^(0.85:ℝ) ≤ (fixedCount (Fin n) g:ℝ)

theorem stable : StableD (admissible (H:=H)) := by
  intro g x hx
  refine ⟨fun e => hx.1 ((MulAut.conj g).injective (e.trans (map_one _).symm)),?_⟩
  have a := fixedConj g⁻¹ (MulAut.conj g x)
  rw [MulAut.conj_apply,show g⁻¹*(g*x*g⁻¹)*g⁻¹⁻¹ = x by group] at a
  exact lt_of_le_of_lt (Nat.cast_le.mpr a) hx.2

theorem agreement {R : ℝ} (hw : 0 < W) (hr : R ≤ 10^5)
    (test : ¬manyFixed a ξ W)
    (sq : ∀ g ∈ J, g^2=1) (cm : ∀ g ∈ J, ∀ h ∈ J, Commute g h)
    {x : H} {U : Finset H} (cos : ∀ u ∈ U, u ∈ J ∧ x*u ∈ zone a ξ (R*W)) :
    Labels admissible J (fun u : U => u.val) := by
  refine ⟨sq,cm,Subtype.val_injective,fun u => (cos _ u.prop).1,?_⟩
  intro i j ne
  have e : i.val⁻¹*j.val ≠ 1 := fun t => ne (Subtype.ext (inv_mul_eq_one.mp t))
  have r (u : U) : (a.gauge ξ).dist (x*u.val) ≤ R*W := (mem_filter.mp (cos _ u.prop).2).2
  have rad : (a.gauge ξ).dist (i.val⁻¹*j.val) ≤ 10^15*W := by
    rw [show i.val⁻¹*j.val = (x*i.val)⁻¹*(x*j.val) by group]
    apply ((a.gauge ξ).triangle _ _).trans
    rw [(a.gauge ξ).rev]
    linarith only [hw,r i,r j,mul_le_mul_of_nonneg_right hr hw.le]
  exact ⟨e,lt_of_not_ge fun b => test ⟨_,rad,e,b⟩⟩

end Ten.Three
end

open Real Filter Equiv Finset
open scoped Classical
noncomputable section
namespace Ten.Interval.Row

open Ten.Involution Ten.Centres Ten.Three

variable {p : Plan} (r : Row p) {n t : ℕ} {H : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Acting H E) (ξ : E) {g : H} {W : ℝ} {σ : Law H}

def FailedTest (σ : Law H) (t : ℕ) (W : ℝ) :=
  ∃ J : Subgroup H, (∀ u ∈ J, u^2=1) ∧ (∀ u ∈ J, ∀ v ∈ J, Commute u v) ∧
    Thick (zone a ξ (r.R*W)) J ((n:ℝ)^((r.Z/3)*t)) ∧ ¬ClearChance σ admissible J

theorem cubeExit (hn : 1 ≤ (n:ℝ)) (ht : 0 < t) (room : 10^7 ≤ (n:ℝ)^(0.001:ℝ))
    (hw : 0 < W) (sym : σ.rev = σ)
    (small : σ.inside (a.gauge ξ) (0.00005*(r.R*W)))
    (ex : r.Exit a ξ g t W) :
    Hit a ξ p.β W ∨ HeavyPower (zone a ξ (10^12*W)) g r.J (fibres n t) ∨
      manyFixed a ξ W ∨ r.FailedTest a ξ σ t W := by
  rcases ex with hit|heavy|⟨⟨J,sq,cm,thick⟩,fail⟩
  · exact .inl hit
  · exact .inr (.inl heavy)
  by_cases high : manyFixed a ξ W
  · exact .inr (.inr (.inl high))
  refine .inr (.inr (.inr ⟨J,sq,cm,thick,?_⟩))
  intro ok
  obtain ⟨x,U,size,cos⟩ := thick
  have hp := zero_lt_one.trans_le hn
  have ne := card_pos.mp (Nat.cast_pos.mp ((rpow_pos_of_pos hp _).trans size))
  have : Nonempty U := ne.to_subtype
  have rad (u : U) : (a.gauge ξ).dist (x*u.val) ≤ r.R*W := (mem_filter.mp (cos _ u.prop).2).2
  have yes := threeFactors (mul_pos r.radPos hw) sym small x rad stable
    (agreement hw r.small high sq cm cos) ok
  rw [Fintype.card_coe] at yes
  exact fail (r.supplyThree a ξ hn ht room size.le yes)

end Ten.Interval.Row
end

#print axioms Ten.Three.outside
#print axioms Ten.Three.threeFactors
#print axioms Ten.Three.agreement
#print axioms Ten.Interval.Row.cubeExit
