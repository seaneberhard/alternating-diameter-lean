import Ten.RmsExperiments
import Ten.TreeWeights

section
/-!
# Two left samples followed by a conditional right sample
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

def together (p : Law H) : Law (H × H) := p.map fun u => (u,u)

def assemble (r : (H × H) × H) := r.1.2⁻¹ * r.2 * r.1.1

def merge (μ : Law (H × H)) (k : H × H → Law H) :=
  (draw μ k).map assemble

theorem mergeMean (μ : Law (H × H)) (k : H × H → Law H) (f : H → ℝ) :
    mean (merge μ k) f =
    mean μ (fun a => mean (k a) (fun b => f (a.2⁻¹*b*a.1))) := by
  rw [merge,pushMean,drawMean]
  rfl

theorem independentMean (p q : Law H) (k : H × H → Law H) (f : H → ℝ) :
    mean (merge (pair p q) k) f =
      mean p (fun l => mean q (fun u => mean (k (l,u)) (fun b => f (u⁻¹*b*l)))) := by
  rw [mergeMean,meanPair]

theorem sharedMean (p : Law H) (k : H × H → Law H) (f : H → ℝ) :
    mean (merge (together p) k) f =
      mean p (fun l => mean (k (l,l)) (fun b => f (l⁻¹*b*l))) := by
  rw [mergeMean,together,pushMean]

theorem nzPair {a : H × H} (e : (pair p q).w a ≠ 0) :
    p.w a.1 ≠ 0 ∧ q.w a.2 ≠ 0 :=
  ⟨fun h => e (by simp [pair,h]),fun h => e (by simp [pair,h])⟩

theorem bothNZ (e : p.w g ≠ 0) (f : q.w h ≠ 0) : (pair p q).w (g,h) ≠ 0 :=
  mul_ne_zero e f

theorem nzTogether {a : H × H} (e : (together p).w a ≠ 0) :
    p.w a.1 ≠ 0 ∧ p.w a.2 ≠ 0 ∧ a.1 = a.2 := by
  obtain ⟨g,h,rfl⟩ := fromMap e
  exact ⟨h,h,rfl⟩

theorem bothSame (e : p.w g ≠ 0) : (together p).w (g,g) ≠ 0 :=
  mapNZ (u:=fun g => (g,g)) e

theorem mergeSupport (a : Supported p U) (b : Supported q U)
    (marg : ∀ z, μ.w z ≠ 0 → p.w z.1 ≠ 0 ∧ q.w z.2 ≠ 0)
    (sub : V ⊆ U) (supp : ∀ z, μ.w z ≠ 0 → Supported (k z) V) :
    Supported (merge μ k) U := by
  intro u nz v hv
  obtain ⟨⟨z,g⟩,mem,rfl⟩ := fromMap nz
  obtain ⟨hz,hg⟩ := drawPos mem
  obtain ⟨l,r⟩ := marg z hz
  change (z.2⁻¹*g*z.1).val v = v
  rw [Subgroup.coe_mul,Perm.mul_apply,a _ l v hv,Subgroup.coe_mul,Perm.mul_apply,
    supp z hz _ hg _ (fun e => hv (sub e)),Subgroup.coe_inv,Perm.inv_def,
    Equiv.symm_apply_eq,b _ r v hv]

end Ten.Passage
end

/-!
## RMS bound for independent left routes and arbitrary conditional right laws
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

theorem separateRms (n1 : 0 ≤ R₁) (n2 : 0 ≤ R₂) (n3 : 0 ≤ H₀)
    (pl : ρ.rmsSq ξ p ≤ R₁^2) (pr : ρ.rmsSq ξ q ≤ R₂^2)
    (mid : ∀ z, (pair p q).w z ≠ 0 → ρ.rmsSq ξ (k z) ≤ H₀^2) :
    ρ.rmsSq ξ (merge (pair p q) k) ≤ (R₁+R₂+H₀)^2 := by
  let f := (ρ.gauge ξ).dist
  let μ := pair p q
  have left : Price μ (fun z => f z.1) R₁ := by
    refine ⟨n1,?_⟩
    rw [show μ = pair p q from rfl,meanPair]
    simp only [Markers.meanConst]
    exact pl
  have right : Price μ (fun z => f z.2) R₂ := by
    refine ⟨n2,?_⟩
    rw [show μ = pair p q from rfl,meanPair]
    simp only [Markers.meanConst]
    exact pr
  have middle : Price (draw μ k) (fun z => f z.2) H₀ :=
    finalPrice (f:=fun _ g => f g) μ n3 mid
  have z := ((left.add right).initial.add middle).less (f:=fun z => f (assemble z))
    (fun z => distNN ρ ξ _) (by
      rintro ⟨⟨l,r⟩,u⟩ _
      change f (r⁻¹*u*l) ≤ f l+f r+f u
      unfold f
      have a := (ρ.gauge ξ).triangle r⁻¹ u
      rw [Law.Gauge.rev] at a
      linarith only [a,(ρ.gauge ξ).triangle (r⁻¹*u) l])
  rw [Acting.rmsSq,merge,Law.mapMean]
  exact z.2

theorem atVector (ρ : Acting H E) (p : Law H) (y : E) :
    ⟪ρ.walk p y,y⟫ = mean p (fun g => ⟪ρ.act g y,y⟫) := by
  simp only [Acting.walkApply,sum_inner,real_inner_smul_left,mean]

theorem conjugateForm (ρ : Acting H E) (x : E) (g u : H) :
    ⟪ρ.act (g⁻¹*u*g) x,x⟫ = ⟪ρ.act u (ρ.act g x),ρ.act g x⟫ := by
  rw [ρ.prod,ρ.prod,mul_apply_eq_comp,mul_apply_eq_comp,ρ.flip g⁻¹,
    inv_inv,real_inner_comm]

theorem sharedPositive (mid : ∀ g, p.w g ≠ 0 → Positive ρ (k (g,g))) :
    Positive ρ (merge (together p) k) := by
  constructor
  · apply Coupon.meanExt
    intro f
    rw [Law.mean_rev]
    change mean _ (fun g => f g⁻¹) = mean _ f
    rw [sharedMean,sharedMean]
    refine equalOn _ fun g h => ?_
    have rev := Law.mean_rev (k (g,g)) (fun u => f (g⁻¹*u*g))
    rw [(mid g h).1] at rev
    simp only [mul_inv_rev,inv_inv,mul_assoc,mean]
    simpa only [mul_assoc] using rev.symm
  · intro x
    rw [atVector,sharedMean]
    apply nonnegOn
    intro g h
    simp only [conjugateForm]
    rw [← atVector]
    exact (mid _ h).2 _

end Ten.Passage
end

#print axioms Ten.Passage.mergeMean
#print axioms Ten.Passage.independentMean
#print axioms Ten.Passage.sharedMean
#print axioms Ten.Passage.nzPair
#print axioms Ten.Passage.bothNZ
#print axioms Ten.Passage.nzTogether
#print axioms Ten.Passage.bothSame
#print axioms Ten.Passage.mergeSupport
#print axioms Ten.Passage.separateRms
#print axioms Ten.Passage.atVector
#print axioms Ten.Passage.conjugateForm
#print axioms Ten.Passage.sharedPositive
end

section
/-!
# The square-root of two factor when the same left move is used at both ends
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

open Real

theorem moveVector (a : Positive ρ p) (x : E) : ρ.rmsSq x p ≤ 2*‖x‖^2 := by
  rw [Acting.rmsIdentity,Charge.D,inner_sub_left,real_inner_self_eq_norm_sq]
  linarith only [a.2 x]

theorem atShift (ρ : Acting H E) (x : E) (l u : H) :
    (ρ.gauge x).dist (l⁻¹*u*l) = (ρ.gauge (ρ.act l x)).dist u := by
  change ‖ρ.act (l⁻¹*u*l) x-x‖ = ‖ρ.act u (ρ.act l x)-ρ.act l x‖
  rw [← ρ.norm l (ρ.act (l⁻¹*u*l) x-x),map_sub,← mul_apply_eq_comp,← ρ.prod,
    ← mul_assoc,mul_inv_cancel_left,ρ.prod,mul_apply_eq_comp]

theorem twoVectors (ρ : Acting H E) (x y : E) (u : H) :
    (ρ.gauge x).dist u ≤ (ρ.gauge (x-y)).dist u + (ρ.gauge y).dist u := by
  have eq : ρ.act u x-x = (ρ.act u (x-y)-(x-y))+(ρ.act u y-y) := by
    rw [map_sub]
    abel
  change ‖ρ.act u x-x‖ ≤ _
  rw [eq]
  exact norm_add_le _ _

theorem sharedRms (n1 : 0 ≤ R₁) (n2 : 0 ≤ H₀)
    (pl : ρ.rmsSq ξ p ≤ R₁^2)
    (mid : ∀ g, p.w g ≠ 0 → ρ.rmsSq ξ (k (g,g)) ≤ H₀^2)
    (ok : ∀ g, p.w g ≠ 0 → Positive ρ (k (g,g))) :
    ρ.rmsSq ξ (merge (together p) k) ≤ (√2*R₁+H₀)^2 := by
  let μ := draw p (fun g => k (g,g))
  let f (z : H × H) := (ρ.gauge (ρ.act z.1 ξ-ξ)).dist z.2
  let d := (ρ.gauge ξ).dist
  have small : Price μ f (√2*R₁) := by
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by norm_num),drawMean]
    refine (meanOn p (g:=fun l => 2*d l^2) (fun l h =>
      moveVector (ok l h) (ρ.act l ξ-ξ))).trans ?_
    rw [Markers.meanScale]
    exact mul_le_mul_of_nonneg_left pl (by norm_num)
  have right : Price μ (fun z => d z.2) H₀ :=
    finalPrice (f:=fun _ g => d g) p n2 mid
  have price := (small.add right).less (f:=fun z => d (z.1⁻¹*z.2*z.1))
    (fun _ => distNN _ _ _) (by
      intro z _
      unfold d f
      rw [atShift]
      exact twoVectors _ _ _ _)
  have z := price.2
  rw [drawMean] at z
  change mean (merge _ _) (fun g => d g ^ 2) ≤ _
  rw [sharedMean]
  exact z

end Ten.Passage
end

#print axioms Ten.Passage.moveVector
#print axioms Ten.Passage.atShift
#print axioms Ten.Passage.twoVectors
#print axioms Ten.Passage.sharedRms
end

section
/-!
# How many prescribed output letters land in the set lost at the next level
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {C₁ C₂ C₃ d₁ d₂ d₃ D₁ D₂ D₃ : ℝ}
    {l u : H} {v : Fin n} {Z M : Finset (Fin n)}

def charge (C d D : ℝ) (M : Finset (Fin n)) := C*M.card+d+D

theorem chargeNN (hc : 0 ≤ C) (hd : 0 ≤ d) (he : 0 ≤ D) (M : Finset (Fin n)) :
    0 ≤ charge C d D M := by unfold charge;positivity

theorem chanceLe (a : Prop) : chance a ≤ 1 := by unfold chance;split <;> norm_num

theorem Cap.hit (a : Cap p U S x C d D) (hd : 0 ≤ d)
    (hv : Free U S x v) (M : Finset (Fin n)) :
    prob p (fun g => g.val v ∈ M) ≤ charge C d D M :=
  (a _ hv M).trans (by
    unfold charge
    linarith only [mul_le_mul_of_nonneg_left (chanceLe (v ∈ M)) hd])

theorem Cap.forAll (a : Cap p U S x C d D) (supp : Supported p U)
    (hc : 0 ≤ C) (hd : 0 ≤ d) (he : 0 ≤ D)
    (v : Fin n) (M : Finset (Fin n)) (mu : M ⊆ U) :
    prob p (fun g => g.val v ∈ M) ≤ charge C d D M + chance (v ∈ S.image x) := by
  have z := chargeNN hc hd he M
  by_cases hx : v ∈ S.image x
  · apply meanUpper
    intro g
    exact (chanceLe _).trans (by rw [chance,ite_eq_left hx];linarith)
  rw [chance,ite_eq_right hx,add_zero]
  by_cases hu : v ∈ U
  · exact a.hit hd ⟨hu,fun i h e => hx (mem_image.mpr ⟨i,h,e.symm⟩)⟩ _
  refine boundOn _ ?_
  intro g hg
  have no : g.val v ∉ M := fun e => hu ((supp.stable hg).mp (mu e))
  rw [chance,ite_eq_right no]
  exact z

def testSet (u : H) (Z M : Finset (Fin n)) :=
  (Z.filter fun z => u.val z ∈ M).map u.val.toEmbedding

theorem testMem : v ∈ testSet u Z M ↔ u.val.symm v ∈ Z ∧ v ∈ M := by
  rw [testSet,mem_map]
  constructor
  · rintro ⟨z,h,rfl⟩
    change u.val.symm (u.val z) ∈ Z ∧ u.val z ∈ M
    rw [Equiv.symm_apply_apply]
    exact mem_filter.mp h
  · rintro ⟨a,b⟩
    exact ⟨u.val.symm v,mem_filter.mpr ⟨a,by simpa⟩,u.val.apply_symm_apply v⟩

theorem Cap.test (a : Cap p U S x C d D) (supp : Supported p U)
    (hc : 0 ≤ C) (hd : 0 ≤ d) (he : 0 ≤ D) (Z M : Finset (Fin n)) (mu : M ⊆ U) :
    mean p (fun g => ((testSet g Z M).card:ℝ)) ≤ Z.card*charge C d D M + S.card := by
  simp only [testSet,card_map]
  have e (g : H) : (((Z.filter fun z => g.val z ∈ M).card):ℝ) =
      ∑ z ∈ Z, chance (g.val z ∈ M) := by
    rw [← sum_boole]
    exact sum_congr rfl fun v _ => by
      by_cases h : g.val v ∈ M <;> simp [chance,h]
  simp_rw [e]
  rw [Markers.probSum p Z (fun v g => g.val v ∈ M)]
  apply (sum_le_sum (fun z _ => a.forAll supp hc hd he z M mu)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add le_rfl
  have le : (Z.filter (fun v => v ∈ S.image x)).card ≤ S.card :=
    (card_le_card (show Z.filter (fun v => v ∈ S.image x) ⊆ S.image x by
      intro v h;exact (mem_filter.mp h).2)).trans card_image_le
  rw [show (∑ z ∈ Z, chance (z ∈ S.image x)) =
    ((Z.filter fun v => v ∈ S.image x).card:ℝ) from by
      rw [← sum_boole]
      exact sum_congr rfl fun v _ => by
        by_cases h : v ∈ S.image x <;> simp [chance,h]]
  exact_mod_cast le

end Ten.Passage
end

/-!
## On the right retain exactly those suffix positions available on both sides
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {C₁ C₂ C₃ d₁ d₂ d₃ D₁ D₂ D₃ : ℝ}
    {l u : H} {v : Fin n} {Z M : Finset (Fin n)}

def shift (l : H) (x : I → Fin n) := fun i => l.val (x i)

def passed (V : Finset (Fin n)) (T : Finset I) (x y : I → Fin n) (a : H × H) :=
  T.filter fun i => a.1.val (x i) ∈ V ∧ a.2.val (y i) ∈ V

theorem passedSub (V : Finset (Fin n)) (T : Finset I) (x y : I → Fin n)
    (a : H × H) : passed V T x y a ⊆ T := filter_subset _ _

theorem passedSlots (V : Finset (Fin n)) (a : H × H)
    (hx : Slots U T x) (hy : Slots U T y) :
    Slots V (passed V T x y a) (shift a.1 x) ∧ Slots V (passed V T x y a) (shift a.2 y) := by
  have sub := passedSub V T x y a
  exact ⟨⟨fun _ h => (mem_filter.mp h).2.1,
    fun _ h _ e eq => hx.inj (sub h) (sub e) (a.1.val.injective eq)⟩,
    ⟨fun _ h => (mem_filter.mp h).2.2,
    fun _ h _ e eq => hy.inj (sub h) (sub e) (a.2.val.injective eq)⟩⟩

theorem Free.ofSubset (hv : Free U S x v) (sub : T ⊆ S) : Free U T x v :=
  ⟨hv.1,fun i h => hv.2 i (sub h)⟩

theorem Free.moved (hv : Free U T x v) (hl : l.val v ∈ V) (u : H) (y : I → Fin n) :
    Free V (passed V T x y (l,u)) (shift l x) (l.val v) :=
  ⟨hl,fun i hi eq => hv.2 i (mem_filter.mp hi).1 (l.val.injective eq)⟩

theorem throughHit (hv : Free U T x v) (hl : l.val v ∈ V)
    (mid : Cap p V (passed V T x y (l,u)) (shift l x) C d D) (Z : Finset (Fin n)) :
    prob p (fun g => (u⁻¹*g*l).val v ∈ Z) ≤
      C*Z.card + d*chance (u.val.symm (l.val v) ∈ Z) + D := by
  have eq (w : Fin n) : w ∈ Z.map u.val.toEmbedding ↔ u.val.symm w ∈ Z := by
    rw [mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      change u.val.symm (u.val j) ∈ Z
      rwa [Equiv.symm_apply_apply]
    exact fun e => ⟨u.val.symm w,e,u.val.apply_symm_apply w⟩
  have e := mid _ (hv.moved hl u y) (Z.map u.val.toEmbedding)
  simp only [card_map,eq] at e
  exact e

theorem outsideHit (hl : l.val v ∉ V) (supp : Supported p V) (u : H)
    (Z : Finset (Fin n)) :
    prob p (fun g => (u⁻¹*g*l).val v ∈ Z) = chance (u.val.symm (l.val v) ∈ Z) := by
  refine (equalOn p (g:=fun _ => chance (u.val.symm (l.val v) ∈ Z)) ?_).trans
    (Markers.meanConst _ _)
  intro g nz
  change chance (u.val.symm (g.val (l.val v)) ∈ Z) = _
  rw [supp _ nz _ hl]

end Ten.Passage
end

#print axioms Ten.Passage.Cap.hit
#print axioms Ten.Passage.Cap.forAll
#print axioms Ten.Passage.testMem
#print axioms Ten.Passage.Cap.test
#print axioms Ten.Passage.passedSub
#print axioms Ten.Passage.passedSlots
#print axioms Ten.Passage.Free.ofSubset
#print axioms Ten.Passage.Free.moved
#print axioms Ten.Passage.throughHit
#print axioms Ten.Passage.outsideHit
end

section
/-!
# An independent left route has no diagonal loss
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {C₁ C₂ C₃ d₁ d₂ d₃ D₁ D₂ D₃ : ℝ}
    {l u : H} {v : Fin n} {Z M : Finset (Fin n)}

theorem separateStep (hv : Free U T x v) (stable : l.val v ∈ U)
    (mid : Cap p V (passed V T x y (l,u)) (shift l x) C 0 D)
    (supp : Supported p V) (hc : 0 ≤ C) (hd : 0 ≤ D) (Z : Finset (Fin n)) :
    prob p (fun g => (u⁻¹*g*l).val v ∈ Z) ≤
      C*Z.card + D + chance (l.val v ∈ testSet u Z (U \ V)) := by
  by_cases hl : l.val v ∈ V
  · have hit := throughHit hv hl mid Z
    rw [zero_mul,add_zero] at hit
    exact hit.trans (le_add_of_nonneg_right (chancePos _))
  rw [outsideHit hl supp,testMem]
  have e : l.val v ∈ U \ V := mem_sdiff.mpr ⟨stable,hl⟩
  rw [and_iff_left e]
  exact le_add_of_nonneg_left (by positivity)

theorem independentCap [DecidableEq I]
    (left : Cap p U S x C₁ 0 D₁) (ls : Supported p U)
    (other : Cap q U S y C₂ d₂ D₂) (os : Supported q U)
    (mid : ∀ a, (pair p q).w a ≠ 0 →
      Cap (k a) V (passed V T x y a) (shift a.1 x) C₃ 0 D₃)
    (supp : ∀ a, (pair p q).w a ≠ 0 → Supported (k a) V)
    (c1 : 0 ≤ C₁) (c2 : 0 ≤ C₂) (d2 : 0 ≤ d₂) (e2 : 0 ≤ D₂)
    (c3 : 0 ≤ C₃) (e3 : 0 ≤ D₃) :
    Cap (merge (pair p q) k) U (S ∪ T) x
      (C₃+C₁*charge C₂ d₂ D₂ (U \ V)) 0 (D₁+D₃+C₁*S.card) := by
  intro v hv Z
  have hS : Free U S x v := hv.ofSubset subset_union_left
  have hT : Free U T x v := hv.ofSubset subset_union_right
  let M := U \ V
  have step (u : H) (hu : q.w u ≠ 0) :
      mean p (fun l => prob (k (l,u)) (fun g => (u⁻¹*g*l).val v ∈ Z)) ≤
        C₃*Z.card + D₃ + (C₁*(testSet u Z M).card+D₁) := by
    have le (l : H) (hl : p.w l ≠ 0) :=
      separateStep (l:=l) (u:=u) hT ((ls.stable hl).mpr hv.1)
        (mid _ (bothNZ hl hu)) (supp _ (bothNZ hl hu)) c3 e3 Z
    have a := left v hS (testSet u Z M)
    rw [zero_mul,add_zero] at a
    apply (meanOn _ le).trans
    rw [meanAdd,Markers.meanConst]
    exact add_le_add le_rfl a
  rw [prob,independentMean,meanSwap]
  apply (meanOn q step).trans
  rw [meanAdd,Markers.meanConst,meanAdd,Markers.meanScale,Markers.meanConst]
  have e := other.test os c2 d2 e2 Z M sdiff_subset
  rw [zero_mul,add_zero]
  unfold M at e ⊢
  linarith only [mul_le_mul_of_nonneg_left e c1]

end Ten.Passage
end

/-!
## The shared left move sends the exceptional part back to the same letter
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {C₁ C₂ C₃ d₁ d₂ d₃ D₁ D₂ D₃ : ℝ}
    {l u : H} {v : Fin n} {Z M : Finset (Fin n)}

theorem sameStepHit (hv : Free U T x v) (stable : l.val v ∈ U)
    (mid : Cap p V (passed V T x x (l,l)) (shift l x) C d D)
    (supp : Supported p V) (hc : 0 ≤ C) (hd : 0 ≤ d) (he : 0 ≤ D)
    (Z : Finset (Fin n)) :
    prob p (fun g => (l⁻¹*g*l).val v ∈ Z) ≤
      C*Z.card + d*chance (v ∈ Z) + D + chance (v ∈ Z)*chance (l.val v ∈ U \ V) := by
  by_cases hl : l.val v ∈ V
  · have hit := throughHit hv hl mid Z
    rw [Equiv.symm_apply_apply] at hit
    exact hit.trans (le_add_of_nonneg_right (mul_nonneg (chancePos _) (chancePos _)))
  rw [outsideHit hl supp,Equiv.symm_apply_apply]
  have e : chance (l.val v ∈ U \ V) = 1 := ite_eq_left (mem_sdiff.mpr ⟨stable,hl⟩)
  rw [e,mul_one]
  exact le_add_of_nonneg_left
    (add_nonneg (add_nonneg (mul_nonneg hc (Nat.cast_nonneg _))
      (mul_nonneg hd (chancePos _))) he)

theorem sameCap [DecidableEq I]
    (left : Cap p U S x C₁ d₁ D₁) (ls : Supported p U)
    (mid : ∀ a, (together p).w a ≠ 0 →
      Cap (k a) V (passed V T x x a) (shift a.1 x) C₃ d₃ D₃)
    (supp : ∀ a, (together p).w a ≠ 0 → Supported (k a) V)
    (d1 : 0 ≤ d₁) (e1 : 0 ≤ D₁)
    (c3 : 0 ≤ C₃) (d3 : 0 ≤ d₃) (e3 : 0 ≤ D₃) :
    Cap (merge (together p) k) U (S ∪ T) x
      C₃ (d₁+d₃+C₁*(U \ V).card) (D₁+D₃) := by
  intro v hv Z
  have hS : Free U S x v := hv.ofSubset subset_union_left
  have hT : Free U T x v := hv.ofSubset subset_union_right
  have step (l : H) (hl : p.w l ≠ 0) :=
    sameStepHit (l:=l) hT ((ls.stable hl).mpr hv.1)
      (mid _ (bothSame hl)) (supp _ (bothSame hl)) c3 d3 e3 Z
  rw [prob,sharedMean]
  apply (meanOn p step).trans
  rw [meanAdd,Markers.meanConst,Markers.meanScale]
  have e := mul_le_mul_of_nonneg_left (left.hit d1 hS (U \ V)) (chancePos (v ∈ Z))
  unfold charge prob at e
  linarith only [e,mul_le_mul_of_nonneg_left (chanceLe (v ∈ Z)) e1]

end Ten.Passage
end

#print axioms Ten.Passage.separateStep
#print axioms Ten.Passage.independentCap
#print axioms Ten.Passage.sameStepHit
#print axioms Ten.Passage.sameCap
end

section
/-!
# Pointwise accounting of errors on a set of requested positions
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {C₁ C₂ C₃ d₁ d₂ d₃ D₁ D₂ D₃ : ℝ}
    {l u : H} {v : Fin n} {Z M : Finset (Fin n)}

variable {E₁ E₂ E₃ : ℝ}

def mistakes (S : Finset I) (x y : I → Fin n) (g : H) : ℝ :=
  ∑ i ∈ S, chance (g.val (x i) ≠ y i)

def dropped (T : Finset I) (V : Finset (Fin n)) (x : I → Fin n) (l : H) : ℝ :=
  ∑ i ∈ T, chance (l.val (x i) ∉ V)

def errors (p : Law H) (S : Finset I) (x y : I → Fin n) := mean p (mistakes S x y)

theorem mistakesNN (S : Finset I) (x y : I → Fin n) (g : H) : 0 ≤ mistakes S x y g :=
  sum_nonneg fun _ _ => chancePos _

theorem errorsExact (a : Exact p S x y) : errors p S x y = 0 := by
  refine (equalOn p (g:=fun _ => 0) ?_).trans (Markers.meanConst _ _)
  intro g nz
  exact sum_eq_zero fun i hi => by simp [chance,a _ nz _ hi]

theorem splitMistakes [DecidableEq I] (e : Disjoint S T) (x y : I → Fin n) (g : H) :
    mistakes (S ∪ T) x y g = mistakes S x y g + mistakes T x y g :=
  sum_union e

theorem orCost {P Q R : Prop} (h : P → Q ∨ R) :
    chance P ≤ chance Q + chance R := by
  by_cases e : P
  · rcases h e with q|r
    · exact (chanceMono (fun _ => q)).trans (le_add_of_nonneg_right (chancePos _))
    · exact (chanceMono (fun _ => r)).trans (le_add_of_nonneg_left (chancePos _))
  rw [chance,ite_eq_right e]
  exact add_nonneg (chancePos _) (chancePos _)

theorem prefixOK {i : I} (fix : ∀ a, a ∉ V → g.val a = a)
    (hz : z i ∉ V) (e : l.val (x i) = z i) (f : u.val (y i) = z i) :
    (u⁻¹*g*l).val (x i) = y i := by
  change u.val.symm (g.val (l.val (x i))) = y i
  rw [e,fix _ hz,Equiv.symm_apply_eq,f]

theorem prefixMistakes (fix : ∀ a, a ∉ V → g.val a = a)
    (hz : ∀ i ∈ S, z i ∉ V) (x y : I → Fin n) (l u : H) :
    mistakes S x y (u⁻¹*g*l) ≤ mistakes S x z l + mistakes S y z u := by
  unfold mistakes
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => orCost ?_
  intro e
  by_cases h : l.val (x i) = z i
  · exact .inr fun h' => e (prefixOK fix (hz i hi) h h')
  exact .inl h

theorem prefixSame (fix : ∀ a, a ∉ V → g.val a = a)
    (hz : ∀ i ∈ S, z i ∉ V) (x : I → Fin n) (l : H) :
    mistakes S x x (l⁻¹*g*l) ≤ mistakes S x z l :=
  sum_le_sum fun i hi => chanceMono fun e h => e (prefixOK fix (hz i hi) h h)

end Ten.Passage
end

/-!
## Each missing suffix position is charged to a hit on the unavailable letters
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {C₁ C₂ C₃ d₁ d₂ d₃ D₁ D₂ D₃ : ℝ}
    {l u : H} {v : Fin n} {Z M : Finset (Fin n)}

variable {E₁ E₂ E₃ : ℝ}

theorem suffixMistakes (l u g : H) (x y : I → Fin n) (V : Finset (Fin n)) (T : Finset I) :
    mistakes T x y (u⁻¹*g*l) ≤
      mistakes (passed V T x y (l,u)) (shift l x) (shift u y) g +
        (dropped T V x l + dropped T V y u) := by
  unfold mistakes dropped passed
  rw [sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases ok : l.val (x i) ∈ V ∧ u.val (y i) ∈ V
  · rw [ite_eq_left ok]
    refine (chanceMono ?_).trans (le_add_of_nonneg_right (add_nonneg (chancePos _) (chancePos _)))
    intro bad eq
    apply bad
    change u.val.symm (g.val (l.val (x i))) = y i
    exact u.val.symm_apply_eq.mpr eq
  rw [ite_eq_right ok,zero_add]
  exact orCost (fun _ => not_and_or.mp ok)

theorem suffixFree [DecidableEq I] (a : Slots U (S ∪ T) x) (dis : Disjoint S T)
    (hi : i ∈ T) : Free U S x (x i) := by
  have e : i ∈ S ∪ T := mem_union_right _ hi
  refine ⟨a.inside _ e,fun j hj eq => ?_⟩
  have same := a.inj e (mem_union_left _ hj) eq
  exact disjoint_left.mp dis hj (same ▸ hi)

theorem meanDrops [DecidableEq I] (a : Slots U (S ∪ T) x) (dis : Disjoint S T)
    (supp : Supported p U) (cap : Cap p U S x C d D) (hd : 0 ≤ d)
    (V : Finset (Fin n)) : mean p (dropped T V x) ≤ T.card * charge C d D (U \ V) := by
  unfold dropped
  rw [Markers.probSum p T (fun i g => g.val (x i) ∉ V)]
  have bad (i) (hi : i ∈ T) : prob p (fun g => g.val (x i) ∉ V) ≤ charge C d D (U \ V) := by
    have e := suffixFree a dis hi
    apply le_trans _ (cap.hit hd e (U \ V))
    exact meanOn p fun g hg => chanceMono
      (fun q => mem_sdiff.mpr ⟨(supp.stable hg).mpr e.1,q⟩)
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum bad

end Ten.Passage
end

/-!
## Expected errors for independent and shared left words
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {C₁ C₂ C₃ d₁ d₂ d₃ D₁ D₂ D₃ : ℝ}
    {l u : H} {v : Fin n} {Z M : Finset (Fin n)}

variable {E₁ E₂ E₃ : ℝ}

variable [DecidableEq I]

def MiddleError (V : Finset (Fin n)) (T : Finset I) (x y : I → Fin n)
    (k : H × H → Law H) (a : H × H) :=
  errors (k a) (passed V T x y a) (shift a.1 x) (shift a.2 y)

theorem splitAtNode (z : I → Fin n) (dis : Disjoint S T) (out : ∀ i ∈ S, z i ∉ V)
    (l u : H) (supp : Supported (k (l,u)) V) (em : MiddleError V T x y k (l,u) ≤ E₃) :
    mean (k (l,u)) (fun g => mistakes (S ∪ T) x y (u⁻¹*g*l)) ≤
      (mistakes S x z l + mistakes S y z u) + (E₃ + (dropped T V x l + dropped T V y u)) := by
  refine (meanOn _ (fun g h => (splitMistakes dis x y (u⁻¹*g*l)).trans_le
    (add_le_add (prefixMistakes (supp g h) out x y l u) (suffixMistakes l u g x y V T)))).trans ?_
  rw [meanAdd,Markers.meanConst,meanAdd,Markers.meanConst]
  exact add_le_add le_rfl (add_le_add em le_rfl)

theorem sameAtNode (z : I → Fin n) (dis : Disjoint S T) (out : ∀ i ∈ S, z i ∉ V)
    (l : H) (supp : Supported (k (l,l)) V) (em : MiddleError V T x x k (l,l) ≤ E₃) :
    mean (k (l,l)) (fun g => mistakes (S ∪ T) x x (l⁻¹*g*l)) ≤
      mistakes S x z l + (E₃ + (dropped T V x l + dropped T V x l)) := by
  refine (meanOn _ (fun g h => (splitMistakes dis x x (l⁻¹*g*l)).trans_le
    (add_le_add (prefixSame (supp g h) out x l) (suffixMistakes l l g x x V T)))).trans ?_
  rw [meanAdd,Markers.meanConst,meanAdd,Markers.meanConst]
  exact add_le_add le_rfl (add_le_add em le_rfl)

theorem independentErrors (dis : Disjoint S T) (out : ∀ i ∈ S, z i ∉ V)
    (a : Slots U (S ∪ T) x) (b : Slots U (S ∪ T) y)
    (ls : Supported p U) (lc : Cap p U S x C₁ d₁ D₁) (d1 : 0 ≤ d₁)
    (rs : Supported q U) (rc : Cap q U S y C₂ d₂ D₂) (d2 : 0 ≤ d₂)
    (left : errors p S x z ≤ E₁) (other : errors q S y z ≤ E₂)
    (supp : ∀ a, (pair p q).w a ≠ 0 → Supported (k a) V)
    (em : ∀ a, (pair p q).w a ≠ 0 → MiddleError V T x y k a ≤ E₃) :
    errors (merge (pair p q) k) (S ∪ T) x y ≤ E₁+E₂+E₃+
      T.card*(charge C₁ d₁ D₁ (U \ V)+charge C₂ d₂ D₂ (U \ V)) := by
  rw [errors,independentMean]
  refine (meanOn p fun l hl => meanOn q fun u hu => splitAtNode z dis out l u
    (supp _ (bothNZ hl hu)) (em _ (bothNZ hl hu))).trans ?_
  simp only [meanAdd,Markers.meanConst]
  unfold errors at left other
  linarith only [left,other,meanDrops a dis ls lc d1 V,meanDrops b dis rs rc d2 V]

theorem sharedErrors (dis : Disjoint S T) (out : ∀ i ∈ S, z i ∉ V)
    (a : Slots U (S ∪ T) x)
    (ls : Supported p U) (lc : Cap p U S x C₁ d₁ D₁) (d1 : 0 ≤ d₁)
    (left : errors p S x z ≤ E₁)
    (supp : ∀ a, (together p).w a ≠ 0 → Supported (k a) V)
    (em : ∀ a, (together p).w a ≠ 0 → MiddleError V T x x k a ≤ E₃) :
    errors (merge (together p) k) (S ∪ T) x x ≤ E₁+E₃+
      2*T.card*charge C₁ d₁ D₁ (U \ V) := by
  rw [errors,sharedMean]
  refine (meanOn p fun l hl => sameAtNode z dis out l
    (supp _ (bothSame hl)) (em _ (bothSame hl))).trans ?_
  simp only [meanAdd,Markers.meanConst]
  unfold errors at left
  linarith only [left,meanDrops a dis ls lc d1 V]

end Ten.Passage
end

#print axioms Ten.Passage.errorsExact
#print axioms Ten.Passage.splitMistakes
#print axioms Ten.Passage.orCost
#print axioms Ten.Passage.prefixMistakes
#print axioms Ten.Passage.prefixSame
#print axioms Ten.Passage.suffixMistakes
#print axioms Ten.Passage.suffixFree
#print axioms Ten.Passage.meanDrops
#print axioms Ten.Passage.splitAtNode
#print axioms Ten.Passage.sameAtNode
#print axioms Ten.Passage.independentErrors
#print axioms Ten.Passage.sharedErrors
end

section
/-!
# A single route estimate with its five numerical bounds
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {e c J M : ℝ}

structure Bill where
  rad : ℝ
  err : ℝ
  cap : ℝ
  diag : ℝ
  dust : ℝ

structure Bill.OK (b : Bill) : Prop where
  rad : 0 ≤ b.rad
  err : 0 ≤ b.err
  cap : 0 ≤ b.cap
  diag : 0 ≤ b.diag
  dust : 0 ≤ b.dust

def Bill.hit (b : Bill) (M : Finset (Fin n)) := charge b.cap b.diag b.dust M

structure Paid (ρ : Acting H E) (ξ : E) (U : Finset (Fin n)) (S : Finset I)
    (x y : I → Fin n) (p : Law H) (b : Bill) : Prop where
  ok : b.OK
  support : Supported p U
  rms : ρ.rmsSq ξ p ≤ b.rad^2
  mistakes : errors p S x y ≤ b.err
  letter : Cap p U S x b.cap b.diag b.dust

def Serves (ρ : Acting H E) (ξ : E) (U : Finset (Fin n)) (S : Finset I)
    (x y : I → Fin n) (b : Bill) (same : Bool) :=
  ∃ p, Paid ρ ξ U S x y p b ∧ (same = true → Positive ρ p)

theorem Cap.more {c' d' D' : ℝ} (h : Cap p U S x c d D)
    (ac : c ≤ c') (ad : d ≤ d') (ae : D ≤ D') : Cap p U S x c' d' D' := by
  intro v hv Z
  exact (h v hv Z).trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right ac (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right ad (chancePos _))) ae)

variable {b l u v : Bill} {same : Bool}

theorem Paid.raise (a : Paid ρ ξ U S x y p b) (ar : b.rad ≤ v.rad) (ae : b.err ≤ v.err)
    (ac : b.cap ≤ v.cap) (ad : b.diag ≤ v.diag) (as' : b.dust ≤ v.dust) :
    Paid ρ ξ U S x y p v :=
  ⟨⟨a.ok.rad.trans ar,a.ok.err.trans ae,a.ok.cap.trans ac,a.ok.diag.trans ad,a.ok.dust.trans as'⟩,
    a.support,a.rms.trans (pow_le_pow_left₀ a.ok.rad ar _),a.mistakes.trans ae,
    a.letter.more ac ad as'⟩

theorem Serves.fromLeaf (leaf : Leaf I ρ ξ U r R C)
    (len : S.card ≤ r) (a : Slots U S x) (f : Slots U S y) (sym : same = true → x = y)
    (ok : b.OK) (rad : 0 ≤ R) (price : R ≤ b.rad) (cap : C ≤ b.cap) :
    Serves ρ ξ U S x y b same := by
  obtain ⟨p,h,e⟩ := leaf S x y len a f
  exact ⟨p,⟨ok,h.support,h.radius.trans (pow_le_pow_left₀ rad price _),
    (errorsExact h.moves).trans_le ok.err,h.entry.more cap ok.diag ok.dust⟩,fun g => e (sym g)⟩

structure Separate (l u v b : Bill) (M : Finset (Fin n)) (s t : ℕ) : Prop where
  ok : b.OK
  leftDiag : l.diag = 0
  nextDiag : v.diag = 0
  cost : l.rad+u.rad+v.rad ≤ b.rad
  errors : l.err+u.err+v.err+t*(l.hit M+u.hit M) ≤ b.err
  entries : v.cap+l.cap*u.hit M ≤ b.cap
  loose : l.dust+v.dust+l.cap*s ≤ b.dust

structure Shared (l v b : Bill) (M : Finset (Fin n)) (t : ℕ) : Prop where
  ok : b.OK
  cost : Real.sqrt 2*l.rad+v.rad ≤ b.rad
  errors : l.err+v.err+2*t*l.hit M ≤ b.err
  entries : v.cap ≤ b.cap
  diag : l.diag+v.diag+l.cap*M.card ≤ b.diag
  loose : l.dust+v.dust ≤ b.dust

end Ten.Passage
end

/-!
## Assembling one call with independent left moves
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {e c J M : ℝ}

variable [DecidableEq I] {b l u v : Bill} {same : Bool}

theorem Serves.separate (a : Slots U (S ∪ T) x) (f : Slots U (S ∪ T) y)
    (dis : Disjoint S T) (sub : V ⊆ U) (out : ∀ i ∈ S, z i ∉ V)
    (pl : Serves ρ ξ U S x z l false) (pr : Serves ρ ξ U S y z u same)
    (next : ∀ h : H × H, Serves ρ ξ V (passed V T x y h)
      (shift h.1 x) (shift h.2 y) v false)
    (terms : Separate l u v b (U \ V) S.card T.card) :
    Serves ρ ξ U (S ∪ T) x y b false := by
  obtain ⟨p,hp,_⟩ := pl
  obtain ⟨q,hq,_⟩ := pr
  choose k hk _ using next
  have supp (g : H × H) (_ : (pair p q).w g ≠ 0) := (hk g).support
  have rad (g : H × H) (_ : (pair p q).w g ≠ 0) := (hk g).rms
  have err (g : H × H) (_ : (pair p q).w g ≠ 0) := (hk g).mistakes
  have ev := (hk (1,1)).ok
  refine ⟨merge (pair p q) k,⟨terms.ok,
    mergeSupport hp.support hq.support (fun _ => nzPair) sub supp,?_,?_,?_⟩,by simp⟩
  · refine (separateRms hp.ok.rad hq.ok.rad ev.rad hp.rms hq.rms rad).trans ?_
    exact pow_le_pow_left₀ (add_nonneg (add_nonneg hp.ok.rad hq.ok.rad) ev.rad) terms.cost _
  · exact (independentErrors dis out a f hp.support hp.letter hp.ok.diag
      hq.support hq.letter hq.ok.diag hp.mistakes hq.mistakes supp err).trans terms.errors
  have lc : Cap p U S x l.cap 0 l.dust := hp.letter.more le_rfl terms.leftDiag.le le_rfl
  have rc (g : H × H) (_ : (pair p q).w g ≠ 0) :=
    (hk g).letter.more le_rfl terms.nextDiag.le le_rfl
  exact (independentCap lc hp.support hq.letter hq.support rc supp hp.ok.cap hq.ok.cap
    hq.ok.diag hq.ok.dust ev.cap ev.dust).more terms.entries terms.ok.diag terms.loose

end Ten.Passage
end

/-!
## Assembling the equal-endpoint call with a shared left move
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {e c J M : ℝ}

variable [DecidableEq I] {b l u v : Bill} {same : Bool}

theorem Serves.shared (a : Slots U (S ∪ T) x)
    (dis : Disjoint S T) (sub : V ⊆ U) (out : ∀ i ∈ S, z i ∉ V)
    (pl : Serves ρ ξ U S x z l same)
    (next : ∀ g : H, Serves ρ ξ V (passed V T x x (g,g))
      (shift g x) (shift g x) v true)
    (terms : Shared l v b (U \ V) T.card) :
    Serves ρ ξ U (S ∪ T) x x b true := by
  obtain ⟨p,hp,_⟩ := pl
  choose h hk sym using next
  let k (a : H × H) := h a.1
  have supp (g : H × H) (_ : (together p).w g ≠ 0) : Supported (k g) V := (hk _).support
  have rad (g : H) (_ : p.w g ≠ 0) : ρ.rmsSq ξ (k (g,g)) ≤ v.rad^2 := (hk g).rms
  have eq (g : H) (_ : p.w g ≠ 0) : Positive ρ (k (g,g)) := sym g rfl
  have err (g : H × H) (e : (together p).w g ≠ 0) : MiddleError V T x x k g ≤ v.err := by
    obtain ⟨u,_,rfl⟩ := fromMap e
    exact (hk u).mistakes
  have rc (g : H × H) (e : (together p).w g ≠ 0) :
      Cap (k g) V (passed V T x x g) (shift g.1 x) v.cap v.diag v.dust := by
    obtain ⟨u,_,rfl⟩ := fromMap e
    exact (hk u).letter
  have ev := (hk 1).ok
  refine ⟨merge (together p) k,⟨terms.ok,mergeSupport hp.support hp.support
    (fun _ h => ⟨(nzTogether h).1,(nzTogether h).2.1⟩) sub supp,?_,?_,?_⟩,
    fun _ => sharedPositive eq⟩
  · exact (sharedRms hp.ok.rad ev.rad hp.rms rad eq).trans
      (pow_le_pow_left₀ (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hp.ok.rad)
        ev.rad) terms.cost _)
  · exact (sharedErrors dis out a hp.support hp.letter hp.ok.diag hp.mistakes supp err).trans
      terms.errors
  · exact (sameCap hp.letter hp.support rc supp hp.ok.diag hp.ok.dust ev.cap ev.diag ev.dust).more
      terms.entries terms.diag terms.loose

end Ten.Passage
end

#print axioms Ten.Passage.Cap.more
#print axioms Ten.Passage.Paid.raise
#print axioms Ten.Passage.Serves.fromLeaf
#print axioms Ten.Passage.Serves.separate
#print axioms Ten.Passage.Serves.shared
end

section
/-!
# Splitting a request and choosing the common prefix
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

theorem splitSlots [DecidableEq I] (len : S.card ≤ m+t) :
    ∃ S₁ S₂, S = S₁ ∪ S₂ ∧ Disjoint S₁ S₂ ∧ S₁.card ≤ m ∧ S₂.card ≤ t := by
  obtain ⟨s,u,e⟩ := le_card_iff_exists_subset_card.mp (min_le_right m S.card)
  refine ⟨s,S \ s,(union_sdiff_of_subset u).symm,disjoint_left.mpr
    (fun _ a b => (mem_sdiff.mp b).2 a),e.le.trans (min_le_left ..),?_⟩
  rw [card_sdiff_of_subset u]
  omega

theorem fitSlots (x : I → Fin n) (len : S.card ≤ M.card) : ∃ z, Slots M S z := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := ↥M) (by simpa using len)
  let z := fun i => if h : i ∈ S then (f ⟨i,h⟩).val else x i
  have hz (i) (h : i ∈ S) : z i = (f ⟨i,h⟩).val := by simp [z,h]
  refine ⟨z,fun i h => (hz _ h).symm ▸ (f ⟨i,h⟩).property,?_⟩
  intro i hi j hj e
  rw [hz i hi,hz j hj] at e
  exact congrArg Subtype.val (f.injective (Subtype.ext e))

theorem Slots.outside (h : Slots (U \ V) S x) : ∀ i ∈ S, x i ∉ V :=
  fun i hi => (mem_sdiff.mp (h.inside i hi)).2

end Ten.Passage
end

/-!
## Four kinds of requests, with separate bounds for the two diagonal cases
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

structure Table where
  t : Bill
  h : Bill
  s : Bill
  a : Bill

structure Handles (I : Type*) (ρ : Acting H E) (ξ : E) (U M : Finset (Fin n))
    (r : ℕ) (b : Table) : Prop where
  anyPair : ∀ {S : Finset I} {x y}, S.card ≤ r → Slots U S x → Slots U S y →
    Serves ρ ξ U S x y b.t false
  target : ∀ {S : Finset I} {x y}, S.card ≤ r → Slots U S x → Slots M S y →
    Serves ρ ξ U S x y b.h false
  fixed : ∀ {S : Finset I} {x}, S.card ≤ r → Slots M S x →
    Serves ρ ξ U S x x b.s true
  back : ∀ {S : Finset I} {x}, S.card ≤ r → Slots U S x →
    Serves ρ ξ U S x x b.a true

structure JoinRule (l v b : Table) (M : Finset (Fin n)) (m t : ℕ) : Prop where
  anyPair : ∀ s ≤ m, ∀ u ≤ t, Separate l.h l.h v.t b.t M s u
  target : ∀ s ≤ m, ∀ u ≤ t, Separate l.h l.s v.t b.h M s u
  fixed : ∀ u ≤ t, Shared l.s v.a b.s M u
  back : ∀ u ≤ t, Shared l.h v.a b.a M u

def StartBill (R C : ℝ) (b : Bill) := b.OK ∧ R ≤ b.rad ∧ C ≤ b.cap

structure StartTable (R C : ℝ) (b : Table) : Prop where
  anyPair : StartBill R C b.t
  target : StartBill R C b.h
  fixed : StartBill R C b.s
  back : StartBill R C b.a

variable {l v b : Table}

theorem Handles.start (h : Leaf I ρ ξ U r R C) (sub : M ⊆ U)
    (pr : 0 ≤ R) (w : StartTable R C b) : Handles I ρ ξ U M r b := by
  refine ⟨fun k a f => ?_,fun k a f => ?_,fun k a => ?_,fun k a => ?_⟩
  · exact Serves.fromLeaf h k a f (by simp) w.anyPair.1 pr w.anyPair.2.1 w.anyPair.2.2
  · exact Serves.fromLeaf h k a (f.enlarge sub) (by simp) w.target.1 pr w.target.2.1 w.target.2.2
  · exact Serves.fromLeaf h k (a.enlarge sub) (a.enlarge sub) (fun _ => rfl)
      w.fixed.1 pr w.fixed.2.1 w.fixed.2.2
  · exact Serves.fromLeaf h k a a (fun _ => rfl) w.back.1 pr w.back.2.1 w.back.2.2

theorem Handles.down (h : Handles I ρ ξ V N t v)
    (len : T.card ≤ t) (hx : Slots U T x) (hy : Slots U T y) (a : H × H) :
    Serves ρ ξ V (passed V T x y a) (shift a.1 x) (shift a.2 y) v.t false :=
  h.anyPair ((card_le_card (passedSub ..)).trans len)
    (passedSlots V a hx hy).1 (passedSlots V a hx hy).2

theorem Handles.loop (h : Handles I ρ ξ V N t v)
    (len : T.card ≤ t) (hx : Slots U T x) (g : H) :
    Serves ρ ξ V (passed V T x x (g,g)) (shift g x) (shift g x) v.a true :=
  h.back ((card_le_card (passedSub ..)).trans len) (passedSlots V (g,g) hx hx).1

end Ten.Passage
end

/-!
## The four recursive calls with the same split and two endpoint laws
-/

open Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D d : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

theorem Handles.combine (left : Handles I ρ ξ U (U \ V) m l)
    (right : Handles I ρ ξ V N t v)
    (sub : V ⊆ U) (room : m ≤ (U \ V).card)
    (pay : JoinRule l v b (U \ V) m t) : Handles I ρ ξ U (U \ V) (m+t) b := by
  constructor
  · intro J x y len
    obtain ⟨s,w,rfl,dis,hs,hw⟩ := splitSlots len
    intro hx hy
    obtain ⟨z,hz⟩ := fitSlots x (hs.trans room)
    exact Serves.separate hx hy dis sub hz.outside
      (left.target hs (hx.weaken subset_union_left) hz)
      (left.target hs (hy.weaken subset_union_left) hz)
      (right.down hw (hx.weaken subset_union_right) (hy.weaken subset_union_right))
      (pay.anyPair _ hs _ hw)
  · intro J x y len
    obtain ⟨s,w,rfl,dis,hs,hw⟩ := splitSlots len
    intro hx h
    have hy := h.enlarge sdiff_subset
    have hz := h.weaken (show s ⊆ _ from subset_union_left)
    exact Serves.separate hx hy dis sub hz.outside
      (left.target hs (hx.weaken subset_union_left) hz) (left.fixed hs hz)
      (right.down hw (hx.weaken subset_union_right) (hy.weaken subset_union_right))
      (pay.target _ hs _ hw)
  · intro J x len
    obtain ⟨s,w,rfl,dis,hs,hw⟩ := splitSlots len
    intro h
    have hx := h.enlarge sdiff_subset
    have hz := h.weaken (show s ⊆ _ from subset_union_left)
    exact Serves.shared hx dis sub hz.outside (left.fixed hs hz)
      (right.loop hw (hx.weaken subset_union_right)) (pay.fixed _ hw)
  · intro J x len
    obtain ⟨s,w,rfl,dis,hs,hw⟩ := splitSlots len
    intro hx
    obtain ⟨z,hz⟩ := fitSlots x (hs.trans room)
    exact Serves.shared hx dis sub hz.outside
      (left.target hs (hx.weaken subset_union_left) hz)
      (right.loop hw (hx.weaken subset_union_right)) (pay.back _ hw)

end Ten.Passage
end

#print axioms Ten.Passage.splitSlots
#print axioms Ten.Passage.fitSlots
#print axioms Ten.Passage.Slots.outside
#print axioms Ten.Passage.Handles.start
#print axioms Ten.Passage.Handles.down
#print axioms Ten.Passage.Handles.loop
#print axioms Ten.Passage.Handles.combine
end

section
/-!
# The two vector recurrences on a finite binary tree
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

inductive Shape where
  | tip
  | fork (left right : Shape)
  deriving Repr, Inhabited

def sum4 (a b : Four) : Four := ⟨a.t+b.t,a.h+b.h,a.s+b.s,a.a+b.a⟩

structure Floor4 (z : ℝ) (x : Four) : Prop where
  t : z ≤ x.t
  h : z ≤ x.h
  s : z ≤ x.s
  a : z ≤ x.a

theorem Floor4.add {a b : Four} (e : Floor4 C a) (f : Floor4 D b) :
    Floor4 (C+D) (sum4 a b) :=
  ⟨add_le_add e.t f.t,add_le_add e.h f.h,add_le_add e.s f.s,add_le_add e.a f.a⟩

namespace Shape

def size : Shape → ℕ
  | tip => 1
  | fork l r => l.size + r.size

def depth : Shape → ℕ
  | tip => 0
  | fork l r => max l.depth r.depth + 1

def turns : Shape → ℕ
  | tip => 0
  | fork l r => max l.turns (r.turns+1)

def fold4 (L : Four → Four) (g : ℝ) (u : Four) : Shape → Four
  | tip => u
  | fork l r => sum4 (L (l.fold4 L g u)) (turnR g (r.fold4 L g u))

def rw (γ : ℝ) := fold4 radiusL γ (radiusRun 1 0)
def ew := fold4 errorL 1 (errorRun 1 0)

theorem sizePos (x : Shape) : 0 < x.size := by
  induction x with
  | tip => exact Nat.zero_lt_one
  | fork l r ih _ => exact Nat.add_pos_left ih _

theorem radiusPos (hg : 0 ≤ γ) (x : Shape) : Floor4 0 (x.rw γ) := by
  induction x with
  | tip =>
    simp only [rw,fold4,radiusRun,f_zero,Nat.zero_add,f_one,pow_zero]
    have h := d_pos
    constructor <;> dsimp only <;> positivity
  | fork l r il ir =>
    have h : Floor4 0 (radiusL (l.rw γ)) :=
      ⟨mul_nonneg (by norm_num) il.h,add_nonneg il.h il.s,
       mul_nonneg d_pos.le il.s,mul_nonneg d_pos.le il.h⟩
    have k : Floor4 0 (turnR γ (r.rw γ)) :=
      ⟨mul_nonneg hg ir.t,mul_nonneg hg ir.t,mul_nonneg hg ir.a,mul_nonneg hg ir.a⟩
    exact (zero_add (0:ℝ)) ▸ h.add k

theorem errorFloor (x : Shape) : Floor4 x.size x.ew := by
  induction x with
  | tip => constructor <;> norm_num [size,ew,fold4,errorRun]
  | fork l r il ir =>
    have hp := Nat.cast_nonneg (α := ℝ) l.size
    have h : Floor4 l.size (errorL l.ew) :=
      ⟨by dsimp only [errorL]; linarith [il.h],
       il.h.trans (le_add_of_nonneg_right (hp.trans il.s)),il.s,il.h⟩
    have k : Floor4 r.size (turnR 1 r.ew) := by
      simp only [turnR,one_mul]
      exact ⟨ir.t,ir.t,ir.a,ir.a⟩
    rw [size,Nat.cast_add]
    exact h.add k

end Shape

end Ten.Passage
end

/-!
## Uniform hypotheses for all calls of bounded depth
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

/-- The leaf radius is supplied separately. `width` is the maximum tuple
length at one leaf. `missing` bounds the number of letters removed in a
single right turn. `limit` is a uniform bound on the coefficient per letter. -/
structure Scale where
  width : ℕ
  steps : ℕ
  count : ℕ
  cap : ℝ
  limit : ℝ
  missing : ℝ
  drop : ℝ
  rate : ℝ
  cap0 : 0 ≤ cap
  limit0 : 0 ≤ limit
  missing0 : 0 ≤ missing
  drop0 : 0 ≤ drop
  rate0 : 0 ≤ rate
  stable : cap*(1+drop)^steps ≤ limit
  rare : limit*missing + (steps:ℝ)^2*(limit*missing)
    + steps*(limit*width)*count ≤ drop

namespace Scale

variable (q : Scale) {j k u w : ℕ}

def coeff (j : ℕ) := q.cap*(1+q.drop)^j
def diag := q.limit*q.missing
def cost := q.limit*q.width
def loss := 2*q.width*q.drop
def slots (u : ℕ) := q.width*u
def dust (j u : ℕ) := (j:ℝ)*q.cost*u
def da (j : ℕ) := (j:ℝ)*q.diag
def ds (j : ℕ) := (j:ℝ)^2*q.diag

theorem diag0 : 0 ≤ q.diag := mul_nonneg q.limit0 q.missing0
theorem cost0 : 0 ≤ q.cost := mul_nonneg q.limit0 (Nat.cast_nonneg _)
theorem loss0 : 0 ≤ q.loss := mul_nonneg (by positivity) q.drop0
theorem dust0 (j u) : 0 ≤ q.dust j u := mul_nonneg
  (mul_nonneg (Nat.cast_nonneg _) q.cost0) (Nat.cast_nonneg _)
theorem da0 (j) : 0 ≤ q.da j := mul_nonneg (Nat.cast_nonneg _) q.diag0
theorem ds0 (j) : 0 ≤ q.ds j := mul_nonneg (sq_nonneg _) q.diag0

theorem coeffMono (le : j ≤ k) : q.coeff j ≤ q.coeff k :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right q.drop0) le) q.cap0

theorem coeffBase (j) : q.cap ≤ q.coeff j := by
  simpa [coeff] using q.coeffMono (Nat.zero_le j)

theorem coeff0 (j) : 0 ≤ q.coeff j := q.cap0.trans (q.coeffBase j)

theorem coeffMax (le : j ≤ q.steps) : q.coeff j ≤ q.limit :=
  (q.coeffMono le).trans q.stable

theorem coeffStep (j) : q.coeff j + q.coeff j*q.drop = q.coeff (j+1) := by
  unfold coeff
  rw [pow_succ]
  ring

theorem smallSet (le : j ≤ q.steps) (e : (M.card:ℝ) ≤ q.missing) :
    q.coeff j*M.card ≤ q.diag :=
  mul_le_mul (q.coeffMax le) e (Nat.cast_nonneg _) q.limit0

theorem rareHit (le : j ≤ q.steps) (u₀ : u ≤ q.count) (e : (M.card:ℝ) ≤ q.missing)
    (h : D ≤ q.ds j) : charge (q.coeff j) D (q.dust j u) M ≤ q.drop := by
  have a : (j:ℝ) ≤ q.steps := by exact_mod_cast le
  have b : (u:ℝ) ≤ q.count := by exact_mod_cast u₀
  have z := mul_nonneg (Nat.cast_nonneg (α := ℝ) q.steps) q.cost0
  exact (add_le_add (add_le_add (q.smallSet le e)
    (h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) a 2) q.diag0)))
    (mul_le_mul (mul_le_mul_of_nonneg_right a q.cost0) b (Nat.cast_nonneg _) z)).trans q.rare

end Scale

end Ten.Passage
end

#print axioms Ten.Passage.Shape.sizePos
#print axioms Ten.Passage.Shape.radiusPos
#print axioms Ten.Passage.Shape.errorFloor
#print axioms Ten.Passage.Scale.coeffMax
#print axioms Ten.Passage.Scale.smallSet
#print axioms Ten.Passage.Scale.rareHit
end

section
/-!
# The four explicit bills at a vertex
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

namespace Scale

variable (q : Scale) {j k u w : ℕ} {a b c x y z : ℝ}

def bill (W : ℝ) (j u : ℕ) (x y D : ℝ) : Bill :=
  ⟨2*W*x,j*q.loss*y,q.coeff j,D,q.dust j u⟩

def table (W : ℝ) (j : ℕ) (p : Shape) : Table :=
  let v := p.rw q.rate
  let e := p.ew
  ⟨q.bill W j p.size v.t e.t 0,
   q.bill W j p.size v.h e.h 0,
   q.bill W j p.size v.s e.s (q.ds j),
   q.bill W j p.size v.a e.a (q.da j)⟩

theorem billOK (hW : 0 ≤ W) (hx : 0 ≤ x) (hy : (u:ℝ) ≤ y) (hD : 0 ≤ D) :
    (q.bill W j u x y D).OK :=
  ⟨mul_nonneg (by positivity) hx,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) q.loss0) ((Nat.cast_nonneg _).trans hy),
    q.coeff0 _,hD,q.dust0 ..⟩

theorem tableOK (hW : 0 ≤ W) (j) (p : Shape) :
    (q.table W j p).t.OK ∧ (q.table W j p).h.OK ∧
    (q.table W j p).s.OK ∧ (q.table W j p).a.OK := by
  have e := p.radiusPos q.rate0
  have k := p.errorFloor
  exact ⟨q.billOK hW e.t k.t le_rfl,q.billOK hW e.h k.h le_rfl,
    q.billOK hW e.s k.s (q.ds0 j),q.billOK hW e.a k.a (q.da0 j)⟩

theorem start (hW : 0 ≤ W) (j) : StartTable W q.cap (q.table W j Shape.tip) := by
  obtain ⟨a,b,c,e⟩ := q.tableOK hW j Shape.tip
  refine ⟨⟨a,?_,q.coeffBase _⟩,⟨b,?_,q.coeffBase _⟩,⟨c,?_,q.coeffBase _⟩,⟨e,?_,q.coeffBase _⟩⟩
  all_goals
    dsimp only [table,bill,Shape.rw,Shape.fold4,radiusRun]
    simp only [Nat.zero_add,f_zero,f_one,pow_zero,one_mul]
    nlinarith [mul_le_mul_of_nonneg_left d_ge hW]

theorem nearHit (le : j ≤ q.steps) (u₀ : u ≤ q.count) (e : (M.card:ℝ) ≤ q.missing)
    (h : D ≤ q.ds j) (W x y) : (q.bill W j u x y D).hit M ≤ q.drop :=
  q.rareHit le u₀ e h

theorem diagStep (j) : q.da j + q.diag = q.da (j+1) := by
  unfold da
  push_cast
  ring

theorem diagStepTwo (j) : q.ds j + q.da j + q.diag ≤ q.ds (j+1) := by
  unfold ds da
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) q.diag0]

end Scale

end Ten.Passage
end

/-!
## Space for the new diagonal and suffix errors
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

namespace Scale

variable (q : Scale) {j k u w : ℕ} {a b c x y z : ℝ}

theorem dustGrowth (j u w) :
    q.dust j u + q.dust j w + q.cost*u ≤ q.dust (j+1) (u+w) := by
  unfold dust
  push_cast
  linarith [mul_nonneg q.cost0 (Nat.cast_nonneg (α := ℝ) w)]

theorem dustShared (j u w) : q.dust j u + q.dust j w ≤ q.dust (j+1) (u+w) :=
  (le_add_of_nonneg_right (mul_nonneg q.cost0 (Nat.cast_nonneg _))).trans (q.dustGrowth j u w)

theorem dustSeparate (le : j ≤ q.steps) (hs : s ≤ q.slots u) (w) :
    q.dust j u + q.dust j w + q.coeff j*s ≤ q.dust (j+1) (u+w) := by
  refine (add_le_add le_rfl ?_).trans (q.dustGrowth j u w)
  unfold cost
  rw [mul_assoc,← Nat.cast_mul]
  exact mul_le_mul (q.coeffMax le) (Nat.cast_le.mpr hs) (Nat.cast_nonneg _) q.limit0

theorem chargeShared (ht : t ≤ q.slots w) (ha : a ≤ q.drop) (hy : (w:ℝ) ≤ y) :
    2*t*a ≤ q.loss*y := by
  have ht' : (t:ℝ) ≤ q.width*(w:ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr ht
  calc
    _ ≤ 2*t*q.drop := mul_le_mul_of_nonneg_left ha (by positivity)
    _ ≤ 2*(q.width*(w:ℝ))*q.drop := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht' (by norm_num)) q.drop0
    _ = q.loss*w := by unfold loss; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy q.loss0

theorem chargeSeparate (ht : t ≤ q.slots w) (ha : a ≤ q.drop) (hb : b ≤ q.drop)
    (hy : (w:ℝ) ≤ y) : t*(a+b) ≤ q.loss*y := by
  calc
    _ ≤ t*(q.drop+q.drop) := mul_le_mul_of_nonneg_left (add_le_add ha hb) (Nat.cast_nonneg _)
    _ = 2*t*q.drop := by ring
    _ ≤ _ := q.chargeShared ht le_rfl hy

theorem errorStep {E₁ E₂ : ℝ} (j : ℕ) (h : E₁ = j*q.loss*y) (w : E₂ ≤ q.loss*y) :
    E₁ + E₂ ≤ ((j+1:ℕ):ℝ)*q.loss*y := by
  push_cast
  rw [h]
  linarith

theorem capStep (j : ℕ) (ha : a ≤ q.drop) :
    q.coeff j + q.coeff j*a ≤ q.coeff (j+1) :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (q.coeff0 j))).trans_eq (q.coeffStep _)

end Scale

end Ten.Passage
end

/-!
## Paying for one independent or shared step
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

namespace Scale

variable (q : Scale) {j k u w : ℕ} {a b c x y z : ℝ}

variable {xl xr xm yl yr ym : ℝ}

theorem paySeparate (le : j ≤ q.steps) (u₀ : u ≤ q.count)
    (e : (M.card:ℝ) ≤ q.missing) (h : D ≤ q.ds j)
    (hs : s ≤ q.slots u) (ht : t ≤ q.slots w)
    (ok : (q.bill W (j+1) (u+w) x y 0).OK)
    (price : x = xl+xm+q.rate*xr) (err : y = yl+ym+yr)
    (hy : ((u+w:ℕ):ℝ) ≤ y) :
    Separate (q.bill W j u xl yl 0) (q.bill W j u xm ym D)
      (q.bill (W*q.rate) j w xr yr 0) (q.bill W (j+1) (u+w) x y 0) M s t := by
  have hl := q.nearHit le u₀ e (q.ds0 _) W xl yl
  have hm := q.nearHit le u₀ e h W xm ym
  refine ⟨ok,rfl,rfl,?_,?_,q.capStep j hm,q.dustSeparate le hs w⟩
  · dsimp only [bill]
    rw [price]
    exact le_of_eq (by ring)
  · refine q.errorStep j ?_ (q.chargeSeparate ht hl hm
      ((Nat.cast_le.mpr (Nat.le_add_left w u)).trans hy))
    dsimp only [bill]
    rw [err]
    ring

theorem payShared (le : j ≤ q.steps) (u₀ : u ≤ q.count)
    (e : (M.card:ℝ) ≤ q.missing) (h : D ≤ q.ds j)
    (ht : t ≤ q.slots w)
    (ok : (q.bill W (j+1) (u+w) x y C).OK)
    (price : x = d*xl+q.rate*xr) (err : y = yl+yr)
    (hy : ((u+w:ℕ):ℝ) ≤ y)
    (step : D+q.da j+q.diag ≤ C) :
    Shared (q.bill W j u xl yl D) (q.bill (W*q.rate) j w xr yr (q.da j))
      (q.bill W (j+1) (u+w) x y C) M t := by
  have hl := q.nearHit le u₀ e h W xl yl
  refine ⟨ok,?_,?_,q.coeffMono (Nat.le_succ _),
    (add_le_add le_rfl (q.smallSet le e)).trans step,q.dustShared j u w⟩
  · dsimp only [bill]
    rw [price]
    unfold d
    exact le_of_eq (by ring)
  · refine q.errorStep j ?_ (q.chargeShared ht hl
      ((Nat.cast_le.mpr (Nat.le_add_left w u)).trans hy))
    dsimp only [bill]
    rw [err]
    ring

end Scale

end Ten.Passage
end

#print axioms Ten.Passage.Scale.tableOK
#print axioms Ten.Passage.Scale.start
#print axioms Ten.Passage.Scale.nearHit
#print axioms Ten.Passage.Scale.diagStepTwo
#print axioms Ten.Passage.Scale.dustSeparate
#print axioms Ten.Passage.Scale.chargeShared
#print axioms Ten.Passage.Scale.chargeSeparate
#print axioms Ten.Passage.Scale.errorStep
#print axioms Ten.Passage.Scale.capStep
#print axioms Ten.Passage.Scale.paySeparate
#print axioms Ten.Passage.Scale.payShared
end

section
/-!
# Checking every entry of the four-row recurrence
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

namespace Scale

variable (q : Scale) {j k u w : ℕ} {a b c x y z : ℝ}

theorem join {p z : Shape} (hW : 0 ≤ W) (le : j ≤ q.steps)
    (u₀ : p.size ≤ q.count) (e : (M.card:ℝ) ≤ q.missing) :
    JoinRule (q.table W j p) (q.table (W*q.rate) j z) (q.table W (j+1) (.fork p z))
      M (q.slots p.size) (q.slots z.size) := by
  have a := (Shape.fork p z).errorFloor
  obtain ⟨ok₁,ok₂,ok₃,ok₄⟩ := q.tableOK hW (j+1) (.fork p z)
  constructor
  · intro s hs t ht
    refine q.paySeparate le u₀ e (q.ds0 j) hs ht ok₁ ?_ ?_ a.t
    · dsimp only [Shape.rw,Shape.fold4,sum4,radiusL,turnR]
      rw [two_mul]
    · dsimp only [Shape.ew,Shape.fold4,sum4,errorL,turnR]
      rw [two_mul,one_mul]
  · intro s hs t ht
    refine q.paySeparate le u₀ e le_rfl hs ht ok₂ rfl ?_ a.h
    dsimp only [Shape.ew,Shape.fold4,sum4,errorL,turnR]
    rw [one_mul]
  · intro t ht
    refine q.payShared le u₀ e le_rfl ht ok₃ rfl ?_ a.s (q.diagStepTwo _)
    dsimp only [Shape.ew,Shape.fold4,sum4,errorL,turnR]
    rw [one_mul]
  · intro t ht
    refine q.payShared le u₀ e (q.ds0 j) ht ok₄ rfl ?_ a.a ?_
    · dsimp only [Shape.ew,Shape.fold4,sum4,errorL,turnR]
      rw [one_mul]
    · rw [zero_add,q.diagStep]

end Scale

end Ten.Passage
end

/-!
## Routing on a decreasing sequence of available sets
-/

open Ten.TreeWeights Equiv Finset Ten.Three Ten.Reload Ten.Transport
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage

variable {I X E : Type*} {n m r t K B A : ℕ}
    {H G : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {φ : G →* L} {S T : Finset I} {U V P : Finset (Fin n)}
    {x y z : I → Fin n} {i : I} {g h : H} {p q : Law H}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : Acting H E} {ξ : E}
    {R W C D γ : ℝ}

variable {μ : Law (H × H)} {k : H × H → Law H} {F : H → ℝ}
    {R₁ R₂ H₀ : ℝ}

variable {M N : Finset (Fin n)} {s : ℕ}

variable {l v b : Table}

variable {q : Scale} {ℓ i j : ℕ} {A : ℕ → Finset (Fin n)} {p : Shape}

structure Ladder (I : Type*) (ρ : Acting H E) (ξ : E) (q : Scale)
    (A : ℕ → Finset (Fin n)) (ℓ : ℕ) (R : ℝ) : Prop where
  radius : 0 ≤ R
  leaf : ∀ i ≤ ℓ, Leaf I ρ ξ (A i) q.width (R*q.rate^i) q.cap
  nested : ∀ i < ℓ, A (i+1) ⊆ A i
  room : ∀ i < ℓ, q.slots q.count ≤ (A i \ A (i+1)).card
  few : ∀ i < ℓ, ((A i \ A (i+1)).card:ℝ) ≤ q.missing

theorem Ladder.reach (h : Ladder I ρ ξ q A ℓ R)
    (size : p.size ≤ q.count) (depth : p.depth ≤ j) (steps : j ≤ q.steps)
    (turns : i + p.turns ≤ ℓ) :
    Handles I ρ ξ (A i) (A i \ A (i+1)) (q.slots p.size)
      (q.table (R*q.rate^i) j p) := by
  induction p generalizing i j with
  | tip =>
    have hr := mul_nonneg h.radius (pow_nonneg q.rate0 i)
    rw [Shape.size,Scale.slots,mul_one]
    exact Handles.start (h.leaf i turns) sdiff_subset hr (q.start hr j)
  | fork p z ip iz =>
    cases j with
    | zero => simp [Shape.depth] at depth
    | succ j =>
      rw [Shape.turns] at turns
      rw [Shape.depth] at depth
      rw [Shape.size] at size
      have hp : p.size ≤ q.count := by omega
      have hz : z.size ≤ q.count := by omega
      have hi : i < ℓ := by omega
      have hj : j ≤ q.steps := by omega
      have L := ip hp (j := j) (by omega) hj (i := i) (by omega)
      have N := iz hz (j := j) (by omega) hj (i := i+1) (by omega)
      rw [pow_succ,← mul_assoc] at N
      have pay := q.join (p := p) (z := z) (mul_nonneg h.radius (pow_nonneg q.rate0 i))
        hj hp (h.few i hi)
      have room : q.slots p.size ≤ q.slots q.count := Nat.mul_le_mul_left _ hp
      rw [Shape.size,show q.slots (p.size+z.size) = q.slots p.size + q.slots z.size from
        Nat.mul_add ..]
      exact L.combine N (h.nested i hi) (room.trans (h.room i hi)) pay

theorem Ladder.root (h : Ladder I ρ ξ q A ℓ R) (size : p.size ≤ q.count)
    (depth : p.depth ≤ q.steps) (turns : p.turns ≤ ℓ) :
    Handles I ρ ξ (A 0) (A 0 \ A 1) (q.slots p.size) (q.table R p.depth p) := by
  simpa only [pow_zero,mul_one] using h.reach size le_rfl depth (i := 0) (by simpa using turns)

end Ten.Passage
end

#print axioms Ten.Passage.Scale.join
#print axioms Ten.Passage.Ladder.reach
#print axioms Ten.Passage.Ladder.root
end
