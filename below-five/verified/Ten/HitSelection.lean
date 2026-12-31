import Ten.BlockProbabilities

/-!
# Passing to events specified by membership

The event and the finset may use different decision procedures.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

variable {G X : Type*} [Fintype G] {σ : Law G} {U : Finset X} {C : ℝ}

theorem countBound (T : G → Finset X) (f : X → G → Prop)
    (e : ∀ s x, x ∈ T s ↔ x ∈ U ∧ f x s)
    (h : ∀ x ∈ U, C ≤ prob σ (f x)) :
    U.card*C ≤ mean σ (fun g => ((T g).card:ℝ)) := by
  refine (meanCountGe σ U f h).trans_eq ?_
  congr 1
  funext s
  have eq : U.filter (fun x => f x s) = T s := by
    ext x
    rw [mem_filter,e]
  rw [eq]

theorem pairedBound (T : G → Finset (X × X)) (F : X → X → G → Prop)
    (e : ∀ s x y, (x,y) ∈ T s ↔ (x,y) ∈ U ×ˢ U ∧ F x y s)
    (h : ∀ x ∈ U, ∑ y ∈ U, prob σ (F x y) ≤ C) :
    mean σ (fun g => ((T g).card:ℝ)) ≤ U.card*C := by
  refine le_trans ?_ (orderedSum F h)
  apply meanLe
  intro s
  apply Nat.cast_le.mpr
  apply card_le_card
  rintro ⟨x,y⟩ hx
  exact mem_filter.mpr ((e s x y).mp hx)

theorem pairedSquares (T : G → Finset X) (f : X → G → Prop)
    (e : ∀ s x, x ∈ T s ↔ x ∈ U ∧ f x s)
    (h : ∀ x ∈ U, ∑ y ∈ U, prob σ (fun s => f x s ∧ f y s) ≤ C) :
    mean σ (fun g => ((T g).card:ℝ)^2) ≤ U.card*C := by
  have b := pairedBound (σ:=σ) (U:=U) (fun s => T s ×ˢ T s)
    (fun x y s => f x s ∧ f y s) (by
      intro s x y
      simp only [mem_product,e]
      tauto) h
  simpa only [card_product,Nat.cast_mul,pow_two] using b


end Ten.Markers
end

/-!
## Two moments for the number of hits

We use a lower bound for a single hit. For the second moment it
is enough to test the first coordinates of the two pairs.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {σ : Law G} {B : ℕ} {U E : Finset X} {A : Blocks X B} {a : G} {C : ℝ}

theorem hitLower (low : PairLower σ X) (A : Blocks X B) (E : Finset X)
    (off : ∀ x ∈ U, a • x ≠ x) :
    U.card*((E.card:ℝ)*((A.domain.card:ℝ)-1)*(1/(2*(Fintype.card X:ℝ)^2))) ≤
      mean σ (fun s => ((marked A U E a s).card:ℝ)) := by
  refine countBound (fun s => marked A U E a s)
    (fun x s => s⁻¹ • x ∈ E ∧ post a s x ∈ A.domain) (by
      intro s x
      simp only [marked,mem_filter]) ?_
  intro x hx
  refine pairsLower (x:=x) (y:=a⁻¹ • x) low E A.domain ?_
  intro h
  apply off x hx
  exact (congrArg (fun z => a • z) h).trans (smul_inv_smul a x)

theorem hitSquares (mix : Spread σ id X C) (cost : 0 ≤ C)
    (A : Blocks X B) (U E : Finset X) (a : G) :
    mean σ (fun s => ((marked A U E a s).card:ℝ)^2) ≤
      U.card*(U.card*((E.card:ℝ)^2*(C*(Fintype.card X:ℝ)^(-2:ℝ)))+
        E.card*(C*(Fintype.card X:ℝ)^(-1:ℝ))) := by
  let F (x : X) (s : G) := s⁻¹ • x ∈ E ∧ post a s x ∈ A.domain
  refine pairedSquares (fun s => marked A U E a s) F (by
    intro s x
    simp only [marked,mem_filter,F]) ?_
  intro x _
  apply rowSum x (by positivity)
  intro y _
  by_cases e : x = y
  · rw [show chance (x = y) = 1 by simp [chance,e],one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine le_trans ?_ (oneHit mix cost E x)
    exact probMono σ fun _ h => h.1.1
  rw [show chance (x = y) = 0 by simp [chance,e],zero_mul,add_zero]
  refine le_trans ?_ (twoHits mix cost E e)
  exact probMono σ fun _ h => ⟨h.1.1,h.2.1⟩


end Ten.Markers
end

/-!
## Pairs removed by a repeated block

Among the pairs starting at x the only possible shared endpoints
occur at a x and a⁻¹ x. Elsewhere we apply the four-letter bound.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {σ : Law G} {B : ℕ} {U E : Finset X} {A : Blocks X B} {a : G} {C : ℝ}

omit [Fintype G] [Fintype X] in
theorem apartEdges {x y : X} (u : a • x ≠ x) (v : a • y ≠ y)
    (e : a • x ≠ y) (f : a⁻¹ • x ≠ y) :
    Disjoint ({x,y} : Finset X) {a⁻¹ • x,a⁻¹ • y} := by
  rw [disjoint_left]
  intro z hz ht
  simp only [mem_insert,mem_singleton] at hz ht
  rcases hz with rfl|rfl <;> rcases ht with p|p
  · exact u ((eq_inv_smul_iff.mp p))
  · exact e ((eq_inv_smul_iff.mp p))
  · exact f p.symm
  · exact v ((eq_inv_smul_iff.mp p))

theorem repeatUpper (mix : Spread σ id X C) (cost : 0 ≤ C)
    (A : Blocks X B) (E : Finset X) (off : ∀ x ∈ U, a • x ≠ x) :
    mean σ (fun s => ((repeats A U E a s).card:ℝ)) ≤
      U.card*(U.card*((E.card:ℝ)^2*(Fintype.card X*B:ℝ)*
        (C*(Fintype.card X:ℝ)^(-4:ℝ)))+
        2*((E.card:ℝ)^2*(C*(Fintype.card X:ℝ)^(-2:ℝ)))) := by
  let F (x y : X) (s : G) := x ≠ y ∧ x ∈ marked A U E a s ∧ y ∈ marked A U E a s ∧
    post a s y ∈ A.part (post a s x)
  refine pairedBound (fun s => repeats A U E a s) F (by
    intro s x y
    simp only [repeats,mem_filter,F]) ?_
  intro x hx
  apply rowSumTwo (a • x) (a⁻¹ • x) (by positivity)
  intro y hy
  have pos := chancePos (a • x = y)
  have pos' := chancePos (a⁻¹ • x = y)
  by_cases ne : x = y
  · have eq : prob σ (F x y) = 0 := by
      simp [F,ne,prob,chance,mean]
    rw [eq]
    positivity
  have two : prob σ (F x y) ≤ (E.card:ℝ)^2*(C*(Fintype.card X:ℝ)^(-2:ℝ)) := by
    refine le_trans ?_ (twoHits mix cost E ne)
    apply probMono
    exact fun s h => ⟨(mem_filter.mp h.2.1).2.1,(mem_filter.mp h.2.2.1).2.1⟩
  by_cases e : a • x = y
  · rw [show chance (a • x = y) = 1 by simp [chance,e],one_mul]
    exact two.trans ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  by_cases f : a⁻¹ • x = y
  · rw [show chance (a⁻¹ • x = y) = 1 by simp [chance,f],one_mul]
    exact two.trans (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity)))
  have t := fourHits mix cost E A (apartEdges (off _ hx) (off _ hy) e f)
    ne ((MulAction.injective a⁻¹).ne ne)
  refine le_trans ?_ t
  apply probMono
  intro s h
  have u := (mem_filter.mp h.2.1).2
  exact ⟨u.1,(mem_filter.mp h.2.2.1).2.1,u.2,h.2.2.2⟩


end Ten.Markers
end

/-!
## Common scale for the estimates

Put M = L e / n, where the probe moves L letters and the test set
has size e. A lower bound proportional to M and an upper bound
proportional to M² suffice to find many successful probes.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

open Real

variable {n L e V b C α M : ℝ}

theorem scaleLower (hn : 0 < n) (hL : 0 ≤ L) (he : 0 ≤ e) (hM : M = L*e/n)
    (hv : 4*α*n ≤ V-1) : 2*α*M ≤ L*(e*(V-1)*(1/(2*n^2))) := by
  rw [hM]
  calc
    _ = L*(e*(4*α*n)*(1/(2*n^2))) := by field_simp;ring
    _ ≤ _ := by gcongr

theorem scaleSquares (hn : 0 < n) (cost : 0 ≤ C) (hM : M = L*e/n)
    (h : 1 ≤ M) :
    L*(L*(e^2*(C*n^(-2:ℝ)))+e*(C*n^(-1:ℝ))) ≤ 2*C*M^2 := by
  rw [rpow_neg hn.le,rpow_neg hn.le,rpow_one,rpow_two]
  calc
    _ = C*(M^2+M) := by rw [hM];field_simp
    _ ≤ _ := by
      have b := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans h) h) cost
      linarith only [b]

theorem scaleRemove (hn : 0 < n) (hM : M = L*e/n) (h : 1 ≤ M)
    (rare : C*(M*b/n+2*(e/n)) ≤ α) :
    L*(L*(e^2*(n*b)*(C*n^(-4:ℝ)))+2*(e^2*(C*n^(-2:ℝ)))) ≤ α*M := by
  rw [rpow_neg hn.le,rpow_neg hn.le,rpow_two,show n^(4:ℝ) = n^(4:ℕ) by norm_cast]
  calc
    _ = C*(M*b/n+2*(e/n))*M := by rw [hM];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right rare (zero_le_one.trans h)


end Ten.Markers
end

/-!
## A positive fraction of the probes suffice

This step uses only an absolute upper bound on the ratio of the
second moment to the square of the first. In particular, the
four-letter estimate need not give a relative error tending to zero.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three


variable {I : Type*} [Fintype I] {p : Law I} {α M K C : ℝ}

theorem weightedCut {d t R : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ R) :
    R*d ≤ R*t+d^2+R^2*chance (t ≤ d) := by
  by_cases e : t ≤ d
  · rw [show chance (t ≤ d) = 1 by simp [chance,e]]
    nlinarith only [sq_nonneg (R-d),sq_nonneg R,sq_nonneg d,mul_nonneg hr ht]
  rw [show chance (t ≤ d) = 0 by simp [chance,e]]
  linarith only [sq_nonneg d,mul_le_mul_of_nonneg_left (le_of_not_ge e) hr]

theorem largeChance {d : I → ℝ} (hm : 0 < M) (ha : 0 < α) (hk : 0 < K)
    (rel : 8*C ≤ α*K) (first : α*M ≤ mean p d)
    (second : mean p (fun i => (d i)^2) ≤ 2*C*M^2) :
    α/(2*K) ≤ prob p (fun i => α/4*M ≤ d i) := by
  have w := meanLe p fun i => weightedCut (d:=d i)
    (show 0 ≤ α/4*M by positivity) (show 0 ≤ K*M by positivity)
  rw [meanScale,meanAdd,meanAdd,meanConst,meanScale] at w
  unfold prob
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < K*M^2 by positivity)
  linarith only [w,second,mul_le_mul_of_nonneg_left first (show 0 ≤ K*M by positivity),
    mul_le_mul_of_nonneg_right rel (sq_nonneg M)]

theorem survive {f g d : I → ℝ} (h : ∀ i, f i ≤ d i + g i)
    (sub : ∀ i, 0 ≤ d i ∧ d i ≤ f i)
    (first : 2*α*M ≤ mean p f) (fee : mean p g ≤ α*M)
    (second : mean p (fun i => (f i)^2) ≤ 2*C*M^2) :
    α*M ≤ mean p d ∧ mean p (fun i => (d i)^2) ≤ 2*C*M^2 := by
  have w := meanLe p h
  rw [meanAdd] at w
  exact ⟨by linarith only [w,first,fee],
    (meanLe p fun i => pow_le_pow_left₀ (sub i).1 (sub i).2 2).trans second⟩

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {σ : Law G} {B : ℕ} {U E : Finset X} {A : Blocks X B} {a : G} {C : ℝ}

theorem manyHits (low : PairLower σ X) (mix : Spread σ id X C) (cost : 0 ≤ C)
    (ha : 0 < α) (hk : 0 < K) (rel : 8*C ≤ α*K)
    (hn : 0 < (Fintype.card X:ℝ))
    (hv : 4*α*Fintype.card X ≤ (A.domain.card:ℝ)-1)
    (hM : M = U.card*E.card/(Fintype.card X:ℝ)) (h : 1 ≤ M)
    (rare : C*(M*B/Fintype.card X+2*((E.card:ℝ)/Fintype.card X)) ≤ α)
    (off : ∀ x ∈ U, a • x ≠ x) :
    α/(2*K) ≤ prob σ (fun s => α/4*M ≤ ((singleHits A U E a s).card:ℝ)) := by
  have one := (scaleLower hn (Nat.cast_nonneg _) (Nat.cast_nonneg _) hM hv).trans
    (hitLower low A E off)
  have two := (hitSquares mix cost A U E a).trans (scaleSquares hn cost hM h)
  have few := (repeatUpper mix cost A E off).trans (scaleRemove hn hM h rare)
  obtain ⟨u,v⟩ := survive (d:=fun s => ((singleHits A U E a s).card:ℝ))
    (fun s => by exact_mod_cast countSingle A U E a s)
    (fun _ => ⟨by positivity,Nat.cast_le.mpr (card_le_card (sdiff_subset))⟩) one few two
  exact largeChance (zero_lt_one.trans_le h) ha hk rel u v


end Ten.Markers
end

#print axioms Ten.Markers.pairedSquares
#print axioms Ten.Markers.hitLower
#print axioms Ten.Markers.hitSquares
#print axioms Ten.Markers.apartEdges
#print axioms Ten.Markers.repeatUpper
#print axioms Ten.Markers.scaleLower
#print axioms Ten.Markers.scaleRemove
#print axioms Ten.Markers.largeChance
#print axioms Ten.Markers.manyHits
