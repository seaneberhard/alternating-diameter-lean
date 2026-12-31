import Ten.LargeReduction

section
/-!
# A lower bound for common multiples by the binomial recurrence
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

theorem pascal {m i j : ℕ} (ji : j ≤ i) (a : (i+1)*i.choose j ∣ m)
    (b : (i+2)*(i+1).choose j ∣ m) :
    (i+2)*(i+1).choose (j+1) ∣ m := by
  let X := (i+2)*(i+1).choose (j+1)
  have c : (j+1)*X ∣ (i+2)*m := by
    have e : (j+1)*X = (i+2)*((i+1)*i.choose j) := by
      rw [Nat.add_one_mul_choose_eq]
      unfold X
      ring
    rw [e]
    exact mul_dvd_mul_left _ a
  have d : (j+1)*X ∣ (i+1-j)*m := by
    have e : (j+1)*X = (i+1-j)*((i+2)*(i+1).choose j) := by
      change (j+1)*((i+2)*(i+1).choose (j+1)) = _
      rw [mul_comm (j+1),mul_assoc,Nat.choose_succ_right_eq]
      ring
    rw [e]
    exact mul_dvd_mul_left _ b
  rw [show i+2 = (j+1)+(i+1-j) by omega,add_mul (j+1)] at c
  exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < j+1) ((Nat.dvd_add_left d).mp c)

theorem chooseDivides {m i : ℕ} (h : ∀ j : ℕ, 1 ≤ j → j ≤ i+1 → j ∣ m)
    (k : ℕ) (le : k ≤ i) : (i+1)*i.choose k ∣ m := by
  induction i generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this]
  | succ i ih =>
    induction k with
    | zero => simpa using h (i+2) (by omega) (by omega)
    | succ k ik => exact pascal (by omega) (ih (fun j a b => h j a (by omega)) k
        (by omega)) (ik (by omega))

theorem consecutive {m i : ℕ} (hm : 0 < m)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ i+1 → j ∣ m) : 2^i ≤ m := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < i+1 by omega)
  rw [← Nat.sum_range_choose,mul_sum]
  have e := sum_le_sum (s:=range (i+1)) (fun k hk =>
    Nat.le_of_dvd hm (chooseDivides h k (Nat.le_of_lt_succ (mem_range.mp hk))))
  rwa [sum_const,card_range,smul_eq_mul] at e


end Reduce

end Ten.Passage
end

/-!
## Disjoint cycles that preclude a short period
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

open scoped Fin.NatCast
abbrev System (m : ℕ) := (i : Fin m) × Fin (i.val+1)

def rotate (m : ℕ) : Perm (System m) :=
  Equiv.sigmaCongrRight (fun i : Fin m => finRotate (i.val+1))

theorem systemSize (m : ℕ) : Fintype.card (System m) ≤ m^2 := by
  rw [Fintype.card_sigma]
  have e := sum_le_sum (s:=univ) (fun i : Fin m => fun _ =>
    (show Fintype.card (Fin (i.val+1)) ≤ m by rw [Fintype.card_fin];exact i.isLt))
  rwa [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← pow_two] at e

theorem shift {m : ℕ} (i : Fin m) (k : ℕ) :
    ((rotate m : System m → System m)^[k]) ⟨i,0⟩ = ⟨i,(k : Fin (i.val+1))⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    change (⟨i,finRotate (i.val+1) (k:Fin (i.val+1))⟩ : System m) = _
    rw [finRotate_apply,Nat.cast_succ]

theorem longTest {m : ℕ} (k : ℕ) (hk : 0 < k)
    (e : ∀ x : System (m+1), (rotate (m+1) : System (m+1) → System (m+1))^[k] x = x) :
    2^m ≤ k := by
  refine consecutive hk ?_
  rintro (_|j) p b
  · omega
  let i : Fin (m+1) := ⟨j,by omega⟩
  have c := e ⟨i,0⟩
  rw [shift] at c
  have v : (k:Fin (i.val+1)) = 0 := by simpa using c
  exact Fin.natCast_eq_zero.mp v

theorem testPower {m : ℕ} (w : L) (b : System (m+1) ↪ Fin n)
    (act : ∀ i, w.val (b i) = b (rotate (m+1) i))
    (k : ℕ) (lo : 0 < k) (hi : k < 2^m) : w^k ≠ 1 := by
  intro hk
  have e : Function.Semiconj b (rotate (m+1)) w.val := fun i => (act i).symm
  apply hi.not_ge
  refine longTest k lo ?_
  intro x
  apply b.injective
  rw [e.iterate_right k x,← Perm.coe_pow]
  change (w^k).val (b x) = b x
  rw [hk]
  rfl


end Reduce

end Ten.Passage
end

#print axioms Ten.Passage.Reduce.pascal
#print axioms Ten.Passage.Reduce.chooseDivides
#print axioms Ten.Passage.Reduce.consecutive
#print axioms Ten.Passage.Reduce.systemSize
#print axioms Ten.Passage.Reduce.shift
#print axioms Ten.Passage.Reduce.longTest
#print axioms Ten.Passage.Reduce.testPower
end

section
/-!
# Prescribing a shift on a family of edges of an involution
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

variable {X : Type*} [Fintype X]

theorem relabel (pn : 0 < n) (h : Accurate p t) (tn : t ≤ n)
    (len : Fintype.card X ≤ t) (a : X ↪ Fin n) (r : Perm X) :
    ∃ u : L, p.w u ≠ 0 ∧ ∀ i : X, u.val (a i) = a (r i) := by
  let b := (Fintype.equivFin X).symm
  have q := Start.lower h len tn (a.injective.comp b.injective)
    (a.injective.comp (r.injective.comp b.injective))
  have e : 0 < imageProb p (a ∘ b) (a ∘ r ∘ b) := lt_of_lt_of_le (by positivity) q
  by_contra bad
  refine e.ne' ?_
  unfold imageProb prob mean
  refine sum_eq_zero ?_
  intro u _
  by_cases z : p.w u = 0
  · simp only [z,zero_mul]
  have no : ¬∀ i, u.val ((a ∘ b) i) = (a ∘ r ∘ b) i := by
    intro f
    apply bad
    refine ⟨u,z,?_⟩
    intro i
    obtain ⟨k,rfl⟩ := b.surjective i
    exact f k
  simp only [chance,ite_eq_right no,mul_zero]

def lowerEnds (g : L) := univ.filter (fun i => i < g.val i)

theorem paired (hg : g*g = 1) (x : Fin n) : g.val (g.val x) = x := by
  change (g*g).val x = x
  rw [hg]
  rfl

theorem enough (hg : g*g = 1) :
    n ≤ (fixed g).card + 2*(lowerEnds g).card := by
  let s := lowerEnds g
  have sub : univ ⊆ fixed g ∪ (s ∪ s.image g.val) := by
    intro x _
    rcases lt_trichotomy x (g.val x) with a|b|c
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,a⟩))))
    · exact mem_union.mpr (.inl (memFixed.mpr b.symm))
    have e : g.val x ∈ s := mem_filter.mpr ⟨mem_univ _,by rwa [paired hg]⟩
    exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_image.mpr ⟨_,e,paired hg x⟩))))
  have a := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at a
  have b := card_union_le s (s.image g.val)
  rw [card_image_of_injective _ g.val.injective] at b
  change n ≤ (fixed g).card + 2*s.card
  omega


end Reduce

end Ten.Passage
end

/-!
## The product with a conjugate contains an arbitrary prescribed permutation
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

variable {X : Type*}

theorem opposite (hg : g*g = 1) (x y : ↥(lowerEnds g)) : x.val ≠ g.val y.val := by
  have hx : x.val < g.val x.val := (mem_filter.mp x.property).2
  have hy : y.val < g.val y.val := (mem_filter.mp y.property).2
  intro e
  rw [e,paired hg] at hx
  exact (lt_asymm hx hy)

def endpoints (hg : g*g = 1) (a : X ↪ ↥(lowerEnds g)) : (Bool × X) ↪ Fin n where
  toFun z := if z.1 then g.val (a z.2).val else (a z.2).val
  inj' := by
    rintro ⟨b,i⟩ ⟨c,j⟩ e
    cases b <;> cases c
    · exact Prod.ext rfl (a.injective (Subtype.ext e))
    · exact False.elim (opposite hg _ _ e)
    · exact False.elim (opposite hg _ _ (Eq.symm e))
    · exact Prod.ext rfl (a.injective (Subtype.ext (g.val.injective e)))

def along (r : Perm X) : Perm (Bool × X) where
  toFun z := (z.1,if z.1 then z.2 else r z.2)
  invFun z := (z.1,if z.1 then z.2 else r.symm z.2)
  left_inv := by rintro ⟨b,x⟩; cases b <;> simp
  right_inv := by rintro ⟨b,x⟩; cases b <;> simp

theorem copy [Fintype X] (pn : 0 < n) (h : Accurate p t) (tn : t ≤ n)
    (hg : g*g = 1) (len : 2*Fintype.card X ≤ t)
    (space : Fintype.card X ≤ (lowerEnds g).card) (r : Perm X) :
    ∃ u : L, p.w u ≠ 0 ∧ ∃ v : X ↪ Fin n, ∀ i : X, (product g u).val (v i) = v (r i) := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α:=X) (β:=↥(lowerEnds g))
    (by simpa only [Fintype.card_coe] using space)
  have l : Fintype.card (Bool × X) ≤ t := by simpa using len
  obtain ⟨u,hu,b⟩ := relabel pn h tn l (endpoints hg a) (along r)
  refine ⟨u,hu,a.trans (Function.Embedding.subtype _),?_⟩
  intro i
  rw [effect]
  have s : u.val (a i).val = (a (r i)).val := b (false,i)
  have t : u.val (g.val (a (r i)).val) = g.val (a (r i)).val := b (true,r i)
  exact (congrArg g.val s).trans t.symm


end Reduce

end Ten.Passage
end

/-!
## A pair of matchings whose product has no short power equal to the identity
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

theorem fitSystem (hn : 4 ≤ n) :
    2*Fintype.card (System (digits n+4)) ≤ first n := by
  have a := digitsLe hn
  have b := highLog hn
  have c : (↑(digits n+4):ℝ) ≤ 7*log n := by push_cast; linarith
  have d : (2:ℝ)*(↑(digits n+4):ℝ)^2 ≤ (1000*log (n:ℝ))^2 := by
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) c 2,sq_nonneg (log n)]
  have e : 2*(digits n+4)^2 ≤ first n := by
    unfold Start.first
    exact_mod_cast d.trans (Nat.le_ceil _)
  exact (Nat.mul_le_mul_left _ (systemSize _)).trans e

theorem isReflection (hg : g*g = 1) (u : L) :
    Reflection g.val (product g u).val := by
  refine ⟨(product g u).val.injective,?_⟩
  have e : product g u * g * product g u = g := by
    have a : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg
    unfold product
    rw [a]
    have b : ∀ z : L, g*(g*z)=z := fun z => by rw [← mul_assoc,hg,one_mul]
    simp only [mul_assoc,b,inv_mul_cancel,mul_inv_cancel_left,mul_one]
  intro x
  change (product g u * g * product g u).val x = _
  rw [e]

def Long (w : L) := ∀ k : ℕ, 0 < k → k ≤ 4*n → w^k ≠ 1

theorem highOrder :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L} {R : ℝ}
      {p : Law L} {g : L}, Ready p D R → g ≠ 1 → D.dist g ≤ R → g*g=1 →
      ¬SmallAt D R → ∃ w : L, D.dist w ≤ 4*R ∧ Reflection g.val w.val ∧ Long w := by
  filter_upwards [firstSize,eventually_ge_atTop 4] with n sz hn
  intro L D R p g ready ng dg hg no
  have a : 100*(fixed g).card ≤ 55*n := by
    rw [fixedCard]
    exact le_of_not_gt fun h => no ⟨g,ng,dg,h⟩
  have b : 10000*first n ≤ n := by
    have := sz.2.2
    nlinarith
  have l := fitSystem hn
  have e : Fintype.card (System (digits n+4)) ≤ (lowerEnds g).card := by
    have := enough hg
    omega
  obtain ⟨u,hu,v,hv⟩ := copy (by omega) ready.2.2 sz.2.1 hg l e (rotate _)
  refine ⟨product g u,productCost dg (ready.2.1 _ hu),isReflection hg _,?_⟩
  intro k p k4
  refine testPower (m:=digits n+3) (product g u) v hv k p ?_
  rw [pow_add]
  have := Reload.covers n
  omega


end Reduce

end Ten.Passage
end

#print axioms Ten.Passage.Reduce.relabel
#print axioms Ten.Passage.Reduce.enough
#print axioms Ten.Passage.Reduce.opposite
#print axioms Ten.Passage.Reduce.copy
#print axioms Ten.Passage.Reduce.fitSystem
#print axioms Ten.Passage.Reduce.isReflection
#print axioms Ten.Passage.Reduce.highOrder
end

section
/-!
# Between two visits to the fixed set of a reflection
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

open Function
variable {w : L} {i j : ℕ}

def visit (w : L) (x : Fin n) := minimalPeriod ((w.val : Fin n → Fin n)^[2]) x

theorem visitPos (w : L) (x : Fin n) : 0 < visit w x :=
  Ten.Periods.positive (w*w) x

theorem clear (r : Reflection g.val w.val) (fx : x ∈ fixed g) (fy : y ∈ fixed g)
    (pos : 0 < i) (hi : i < visit w x) :
    (w.val : Fin n → Fin n)^[i] x ≠ y := by
  intro e
  have q := (r.fixed (memFixed.mp fx) i).mp (by rw [e];exact memFixed.mp fy)
  exact hi.not_ge (Nat.le_of_dvd pos q.minimalPeriod_dvd)

theorem compareVisits (r : Reflection g.val w.val) (fx : x ∈ fixed g) (fy : y ∈ fixed g)
    (hi : i < visit w x) (a : (w.val : Fin n → Fin n)^[i] x =
        (w.val : Fin n → Fin n)^[j] y) : i ≤ j := by
  by_contra! lt
  have q : (w.val : Fin n → Fin n)^[i-j] x = y := by
    apply r.inj.iterate j
    rw [← iterate_add_apply,Nat.add_sub_of_le lt.le]
    exact a
  exact clear r fx fy (by omega) (by omega) q

def interval (w : L) (v : Fin n × ℕ) := (w.val : Fin n → Fin n)^[v.2] v.1

theorem disjointVisits (r : Reflection g.val w.val) {U : Finset (Fin n)}
    (sub : U ⊆ fixed g) (span : ∀ x ∈ U, k ≤ visit w x) :
    Set.InjOn (interval w) (U ×ˢ range k : Finset _) := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
  obtain ⟨hx,hi⟩ := mem_product.mp hx
  obtain ⟨hy,hj⟩ := mem_product.mp hy
  have a := (mem_range.mp hi).trans_le (span _ hx)
  have b := (mem_range.mp hj).trans_le (span _ hy)
  have e : i = j := le_antisymm (compareVisits r (sub hx) (sub hy) a eq)
    (compareVisits r (sub hy) (sub hx) b (Eq.symm eq))
  subst j
  exact Prod.ext (r.inj.iterate i eq) rfl


end Reduce

end Ten.Passage
end

/-!
## Counting the short and long segments
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

open Function
variable {w : L}

def row (g w : L) (k : ℕ) := (fixed g).filter (fun x => visit w x = k)
def rest (g w : L) (k : ℕ) := (fixed g).filter (fun x => k < visit w x)

theorem longPart (r : Reflection g.val w.val) (k : ℕ) :
    (rest g w k).card*k ≤ n := by
  have e := card_le_card_of_injOn (interval w)
    (t:=univ) (fun _ _ => mem_univ _) (disjointVisits (k:=k) (U:=rest g w k)
      r (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2.le))
  rwa [card_product,card_range,card_univ,Fintype.card_fin] at e

theorem shifted (w : L) (x : Fin n) (j : ℕ) (v : visit w x = k) :
    interval w (x,j) ∈ fixed (w^(2*k)) := by
  rw [memFixed]
  change (w.val^(2*k)) ((w.val : Fin n → Fin n)^[j] x) = _
  rw [Perm.coe_pow,← iterate_add_apply,add_comm,iterate_add_apply,iterate_mul,← v]
  exact congrArg ((w.val : Fin n → Fin n)^[j]) (isPeriodicPt_minimalPeriod _ _)

theorem shortPart (r : Reflection g.val w.val) (k : ℕ) :
    (row g w k).card*k ≤ (fixed (w^(2*k))).card := by
  have e := card_le_card_of_injOn (interval w)
    (t:=fixed (w^(2*k))) (fun z hz =>
      shifted w z.1 z.2 (mem_filter.mp (mem_product.mp hz).1).2)
    (disjointVisits (k:=k) (U:=row g w k) r (filter_subset _ _)
      (fun x hx => (mem_filter.mp hx).2.ge))
  rwa [card_product,card_range] at e

theorem countAll (g w : L) (k : ℕ) :
    (fixed g).card ≤ (rest g w k).card + ∑ i ∈ Icc 1 k, (row g w i).card := by
  have sub : fixed g ⊆ rest g w k ∪ (Icc 1 k).biUnion (row g w) := by
    intro x hx
    rw [mem_union]
    by_cases a : k < visit w x
    · exact .inl (mem_filter.mpr ⟨hx,a⟩)
    exact .inr (mem_biUnion.mpr ⟨visit w x,mem_Icc.mpr ⟨visitPos _ _,le_of_not_gt a⟩,
      mem_filter.mpr ⟨hx,rfl⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (add_le_add le_rfl card_biUnion_le))


end Reduce

end Ten.Passage
end

/-!
## A dyadic upper bound on the harmonic sum
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

def harmonic (k : ℕ) := ∑ i ∈ Icc 1 k, 1/(i:ℝ)

theorem doubleHarmonic (k : ℕ) (hk : 0 < k) : harmonic (2*k) ≤ harmonic k+1 := by
  have e : Icc 1 (2*k) = Icc 1 k ∪ Ioc k (2*k) := by
    ext i
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have d : Disjoint (Icc 1 k) (Ioc k (2*k)) := by
    rw [disjoint_left]
    intro i hi he
    exact (mem_Ioc.mp he).1.not_ge (mem_Icc.mp hi).2
  unfold harmonic
  rw [e,sum_union d]
  refine add_le_add (le_refl _) ?_
  have b := sum_le_sum (s:=Ioc k (2*k)) (fun i hi =>
    one_div_le_one_div_of_le (show (0:ℝ) < k by positivity)
      (Nat.cast_le.mpr (mem_Ioc.mp hi).1.le))
  rw [sum_const,Nat.card_Ioc,show 2*k-k=k by omega,nsmul_eq_mul] at b
  refine b.trans_eq ?_
  field_simp

theorem harmonicTwo (t : ℕ) : harmonic (2^t) ≤ t+1 := by
  induction t with
  | zero => simp [harmonic]
  | succ k ih =>
    rw [pow_succ',Nat.cast_succ]
    exact (doubleHarmonic _ (by positivity)).trans (add_le_add ih le_rfl)

theorem harmonicBound (kn : k ≤ n) : harmonic k ≤ digits n+1 := by
  refine le_trans ?_ (harmonicTwo _)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (kn.trans (Reload.covers n))⟩
  intro i _ _
  positivity


end Reduce

end Ten.Passage
end

#print axioms Ten.Passage.Reduce.visitPos
#print axioms Ten.Passage.Reduce.clear
#print axioms Ten.Passage.Reduce.disjointVisits
#print axioms Ten.Passage.Reduce.longPart
#print axioms Ten.Passage.Reduce.shifted
#print axioms Ten.Passage.Reduce.shortPart
#print axioms Ten.Passage.Reduce.countAll
#print axioms Ten.Passage.Reduce.doubleHarmonic
#print axioms Ten.Passage.Reduce.harmonicBound
end

section
/-!
# Selecting a return cutoff with room for both losses
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

open Asym
variable {α β ε : ℝ}

theorem cutoff (a : 0 < α) (b : α ≤ 1) (h : β < α) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ 8*(k:ℝ) ≤ (n:ℝ)^(1-α+ε) ∧
      (n:ℝ)/k + (digits n+1:ℝ)*(n:ℝ)^β < (n:ℝ)^α := by
  let t := 1-α+min (α/2) (ε/2)
  have p : 0 < t := add_pos_of_nonneg_of_pos (by linarith) (lt_min (by linarith) (by linarith))
  have lt : t < 1 := by unfold t;linarith only [min_le_left (α/2) (ε/2),a]
  have av : t < 1-α+ε := by unfold t;linarith only [min_le_right (α/2) (ε/2),e]
  have g : 1-t < α := by
    have z : 0 < min (α/2) (ε/2) := lt_min (by linarith) (by linarith)
    unfold t
    linarith
  have u := (up_pw degrees t).ceil p.le
  have d := (down_pw degrees t).ceil
  have q := (up_n degrees).div d
  have v := ((up_digits degrees).plus (Up.const degrees zero_le_one)).mul (up_pw degrees β)
  have w := (q.add v).lt (down_pw degrees α) (max_lt g (by simpa using h))
  filter_upwards [d.npos,u.nle (down_n degrees) lt,
    (u.cmul (by norm_num : (0:ℝ) ≤ 8)).bound _ av,w] with n pk kn cost val
  exact ⟨_,pk,kn,cost,val⟩


end Reduce

end Ten.Passage
end

/-!
## A common short return time with nearly as many letters as the original fixed set
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

variable {w : L} {B : ℝ}

theorem manyReturns (r : Reflection g.val w.val) (pk : 0 < k) (kn : k ≤ n)
    (nb : 0 ≤ B) (big : (n:ℝ)/k + (digits n+1:ℝ)*B < F g) :
    ∃ j ∈ Icc 1 k, B ≤ F (w^(2*j)) := by
  by_contra! fail
  have a : ((rest g w k).card:ℝ) ≤ (n:ℝ)/k := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<k)]
    exact_mod_cast longPart r k
  have b (j : ℕ) (hj : j ∈ Icc 1 k) : ((row g w j).card:ℝ) ≤ 1/(j:ℝ)*B := by
    have hp : 0 < j := (mem_Icc.mp hj).1
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity : (0:ℝ)<j)]
    have e : ((row g w j).card:ℝ)*j ≤ F (w^(2*j)) := by
      unfold F
      exact_mod_cast shortPart r j
    exact e.trans (fail j hj).le
  have c := sum_le_sum b
  rw [← sum_mul] at c
  have d := c.trans (mul_le_mul_of_nonneg_right (harmonicBound kn) nb)
  apply big.not_ge
  apply le_trans _ (add_le_add a d)
  unfold F
  exact_mod_cast countAll g w k

theorem exitPower (r : Reflection g.val w.val) (long : Long w) (dw : D.dist w ≤ 4*R)
    (hr : 0 ≤ R) (pk : 0 < k) (kn : k ≤ n)
    (nb : 0 ≤ B) (big : (n:ℝ)/k + (digits n+1:ℝ)*B < F g) :
    ∃ a : L, a*a ≠ 1 ∧ B ≤ F a ∧ D.dist a ≤ R*(8*k) := by
  obtain ⟨j,hj,b⟩ := manyReturns r pk kn nb big
  obtain ⟨jp,jk⟩ := mem_Icc.mp hj
  refine ⟨w^(2*j),?_,b,(Centres.powGauge D _ _).trans ?_⟩
  · rw [← pow_add]
    exact long _ (by omega) (by omega)
  push_cast
  have u : (j:ℝ) ≤ k := by exact_mod_cast jk
  nlinarith only [mul_le_mul_of_nonneg_left dw (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left u hr]


end Reduce

end Ten.Passage
end

/-!
## Replacing an involution at additional radius exponent one minus its fixed-point exponent
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

variable {α β P B s ε : ℝ}

theorem replace (a : 0 < α) (b : α ≤ 1) (h : β < α) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L} {R : ℝ}
      {p : Law L} {g : L}, Ready p D R → 0 ≤ R → g ≠ 1 → D.dist g ≤ R →
      (n:ℝ)^α ≤ F g → ¬SmallAt D R →
      ∃ w : L, w*w ≠ 1 ∧ (n:ℝ)^β ≤ F w ∧ D.dist w ≤ R*(n:ℝ)^(1-α+ε) := by
  filter_upwards [highOrder,cutoff a b h e,eventually_ge_atTop 1] with n high cut hn
  intro L D R p g ready rh ng dg many no
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  by_cases inv : g*g = 1
  · obtain ⟨w,dw,r,long⟩ := high ready ng dg inv no
    obtain ⟨k,pk,kn,cost,val⟩ := cut
    obtain ⟨x,hx,fx,dx⟩ := exitPower r long dw rh pk kn (by positivity : 0 ≤ (n:ℝ)^β)
      (val.trans_le many)
    exact ⟨x,hx,fx,dx.trans (mul_le_mul_of_nonneg_left cost rh)⟩
  exact ⟨g,inv,(rpow_le_rpow_of_exponent_le one h.le).trans many,
    dg.trans (le_mul_of_one_le_right rh (one_le_rpow one (by linarith)))⟩


end Reduce

end Ten.Passage
end

/-!
## The fixed-letter preparation theorem
-/
open Equiv Finset Real Filter Ten.Reload Ten.Inspection Ten.Start Ten.Shrink Ten.Three
open scoped Classical RealInnerProductSpace
noncomputable section
namespace Ten.Passage
namespace Reduce

variable {n k t : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L} {g u : L}
    {D : Law.Gauge L} {R S W : ℝ} {x y a b : Fin n}

variable {α β P B s ε : ℝ}

theorem prepare (ps : 1/2 < s) (ss : s < 1) (gap : β < 2*s-1)
    (sp : s < 1-P) (a : 0 < α) (b : α ≤ 1) (h : β < α)
    (hb : 0 ≤ B) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L} {R : ℝ}
      {p : Law L} {g : L}, Ready p D R → 0 ≤ R → g ≠ 1 → D.dist g ≤ R →
      (n:ℝ)^α ≤ F g → (g*g ≠ 1 ∨ s ≤ α ∨ 1-α ≤ B) →
      Found D (R*(n:ℝ)^(B+ε)) β P := by
  filter_upwards [beforeSquare ps ss gap sp (half_pos e),replace a b h (half_pos e),
    eventually_ge_atTop 1] with n reduce now hn
  intro L D R p g ready rh ng dg many opt
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have direct (q : (n:ℝ)^s ≤ F g ∨ g*g ≠ 1) : Found D (R*(n:ℝ)^(B+ε)) β P := by
    refine (reduce ready rh ng dg (q.imp_right fun ne =>
      ⟨ne,(rpow_le_rpow_of_exponent_le one h.le).trans many⟩)).raise ?_
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one (by linarith)) rh
  rcases opt with ne|large|cost
  · exact direct (.inr ne)
  · exact direct (.inl ((rpow_le_rpow_of_exponent_le one large).trans many))
  by_cases sm : SmallAt D R
  · exact .inl (sm.raise (le_mul_of_one_le_right rh (one_le_rpow one (by linarith))))
  obtain ⟨w,nw,fw,dw⟩ := now ready rh ng dg many sm
  have up := le_mul_of_one_le_right rh (one_le_rpow one
    (by linarith : 0 ≤ 1-α+ε/2))
  have ne : w ≠ 1 := by intro he; simp [he] at nw
  refine (reduce (ready.enlarge up) (rh.trans up) ne dw (.inr ⟨nw,fw⟩)).raise ?_
  rw [mul_assoc,← rpow_add (zero_lt_one.trans_le one)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one (by linarith)) rh


end Reduce

end Ten.Passage
end

#print axioms Ten.Passage.Reduce.cutoff
#print axioms Ten.Passage.Reduce.manyReturns
#print axioms Ten.Passage.Reduce.exitPower
#print axioms Ten.Passage.Reduce.replace
#print axioms Ten.Passage.Reduce.prepare
end
