import Ten.CommonFamilies
import Ten.BlockRestrictions

/-!
# Counting images under the inverse mask

The lower bound is only used for a pair of different points.
For the upper bounds we count unordered image sets.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

variable {I J : Type*} [Fintype I] (p : Law I)

theorem meanConst (c : ℝ) : mean p (fun _ => c) = c := by
  rw [mean,← sum_mul,p.total,one_mul]

theorem meanScale (c : ℝ) (f : I → ℝ) : mean p (fun i => c*f i) = c*mean p f := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem meanSum (s : Finset J) (f : J → I → ℝ) :
    mean p (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, mean p (f j) := by
  simp only [mean,mul_sum]
  rw [sum_comm]

theorem probSum (s : Finset J) (A : J → I → Prop) :
    mean p (fun i => ∑ j ∈ s, chance (A j i)) = ∑ j ∈ s, prob p (A j) :=
  meanSum p s (fun j i => chance (A j i))

theorem meanCount (s : Finset J) (A : J → I → Prop) :
    mean p (fun i => ((s.filter fun j => A j i).card:ℝ)) = ∑ j ∈ s, prob p (A j) := by
  rw [← probSum]
  simp only [chance,sum_boole]

theorem meanCountLe (s : Finset J) (A : J → I → Prop) {c : ℝ}
    (h : ∀ j ∈ s, prob p (A j) ≤ c) :
    mean p (fun i => ((s.filter fun j => A j i).card:ℝ)) ≤ s.card*c := by
  rw [meanCount]
  have b := sum_le_sum h
  rwa [sum_const,nsmul_eq_mul] at b

theorem meanCountGe (s : Finset J) (A : J → I → Prop) {c : ℝ}
    (h : ∀ j ∈ s, c ≤ prob p (A j)) :
    s.card*c ≤ mean p (fun i => ((s.filter fun j => A j i).card:ℝ)) := by
  rw [meanCount]
  have b := sum_le_sum h
  rwa [sum_const,nsmul_eq_mul] at b

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {σ : Law G} {x y : X} {C : ℝ}

def PairLower (σ : Law G) (X : Type*) [Fintype X] [MulAction G X] :=
  ∀ a b u v : X, a ≠ b → u ≠ v →
    (1:ℝ)/(2*(Fintype.card X:ℝ)^2) ≤
      prob σ (fun g => g⁻¹ • a = u ∧ g⁻¹ • b = v)

omit [Fintype X] in
theorem singleSum (U : Finset X) (x : X) :
    (∑ u ∈ U, chance (x = u)) = chance (x ∈ U) := by
  by_cases h : x ∈ U
  · rw [sum_eq_single_of_mem x h]
    · simp [chance,h]
    · intro y _ e
      simp [chance,Ne.symm e]
  · rw [sum_eq_zero]
    · simp [chance,h]
    · intro y hy
      have : x ≠ y := fun e => h (e.symm ▸ hy)
      simp [chance,this]

theorem pairsLower (low : PairLower σ X) (U V : Finset X) (ne : x ≠ y) :
    (U.card:ℝ)*(V.card-1 : ℝ)*(1/(2*(Fintype.card X:ℝ)^2)) ≤
    prob σ (fun g => g⁻¹ • x ∈ U ∧ g⁻¹ • y ∈ V) := by
  let c := (1:ℝ)/(2*(Fintype.card X:ℝ)^2)
  let f (u v : X) (g : G) := chance (g⁻¹ • x = u ∧ g⁻¹ • y = v)
  have m (u : X) : ((V.card:ℝ)-1)*c ≤ ∑ v ∈ V, mean σ (f u v) := by
    have b := sum_le_sum (s:=V.erase u) (fun v hv => low x y u v ne (Ne.symm (mem_erase.mp hv).1))
    rw [sum_const,nsmul_eq_mul] at b
    have e : (V.card:ℝ)-1 ≤ ((V.erase u).card:ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show V.card ≤ (V.erase u).card+1 by
        by_cases h : u ∈ V
        · have := card_erase_add_one h
          omega
        rw [erase_eq_of_notMem h];omega)
    refine (mul_le_mul_of_nonneg_right e (show 0 ≤ c by unfold c;positivity)).trans ?_
    refine b.trans ?_
    exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun v _ _ =>
      meanLower σ (fun _ => chancePos _))
  have t := sum_le_sum (s:=U) (fun u _ => m u)
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at t
  refine t.trans ?_
  simp_rw [← meanSum]
  apply meanLe
  intro g
  have eq (P Q : Prop) : chance (P ∧ Q) = chance P*chance Q := by
    by_cases p : P <;> simp [chance,p]
  simp only [f,eq,← mul_sum,← sum_mul,singleSum,le_refl]

end Ten.Markers
end

/-!
## Upper bounds for two and four prescribed images

For pairs with disjoint endpoints we count the possible unordered
sets of all four images. The two endpoints in the common block
have at most nB ordered possibilities.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

variable {X : Type*} {B : ℕ}

def pairs (U V : Finset X) := U.biUnion fun x => V.image fun y => ({x,y} : Finset X)
def nearPairs (A : Blocks X B) :=
  A.domain.biUnion fun x => (A.part x).image fun y => ({x,y} : Finset X)
def merge (U V : Finset (Finset X)) := U.biUnion fun S => V.image (S ∪ ·)

theorem pairsSize (U V : Finset X) : (pairs U V).card ≤ U.card*V.card :=
  card_biUnion_le_card_mul U (fun x => V.image fun y => ({x,y} : Finset X)) V.card
    (fun _ _ => card_image_le)

theorem nearSize (A : Blocks X B) : (nearPairs A).card ≤ A.domain.card*B :=
  card_biUnion_le_card_mul A.domain
    (fun x => (A.part x).image fun y => ({x,y} : Finset X)) B
    (fun x h => card_image_le.trans_eq (A.size x h))

theorem mergeSize (U V : Finset (Finset X)) : (merge U V).card ≤ U.card*V.card :=
  card_biUnion_le_card_mul U (fun S => V.image (S ∪ ·)) V.card (fun _ _ => card_image_le)

variable {G : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {σ : Law G} {a b c d : X} {C : ℝ}

theorem oneHit (mix : Spread σ id X C) (cost : 0 ≤ C) (U : Finset X) (a : X) :
    prob σ (fun g => g⁻¹ • a ∈ U) ≤
      U.card*(C*(Fintype.card X:ℝ)^(-1:ℝ)) := by
  let A := U.image (fun x => ({x} : Finset X))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (show A.card ≤ U.card from card_image_le)) (by positivity))
  have h := mix.hits cost A (v:=1) (S:={a}) (by decide) (card_singleton a)
  rw [Nat.cast_one] at h
  refine le_trans ?_ h
  apply probMono
  intro g hg
  refine mem_image.mpr ⟨_,hg,?_⟩
  simp [move]

theorem twoHits (mix : Spread σ id X C) (cost : 0 ≤ C) (U : Finset X) (ne : a ≠ b) :
    prob σ (fun g => g⁻¹ • a ∈ U ∧ g⁻¹ • b ∈ U) ≤
      (U.card:ℝ)^2*(C*(Fintype.card X:ℝ)^(-2:ℝ)) := by
  have q : ((pairs U U).card:ℝ) ≤ (U.card:ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast pairsSize U U
  refine le_trans ?_ (mul_le_mul_of_nonneg_right q (by positivity))
  have h := mix.hits cost (pairs U U) (v:=2) (S:={a,b}) (by decide) (by simp [ne])
  rw [Nat.cast_ofNat] at h
  refine le_trans ?_ h
  apply probMono
  rintro g ⟨e,f⟩
  refine mem_biUnion.mpr ⟨_,e,mem_image.mpr ⟨_,f,?_⟩⟩
  simp [move]

theorem fourHits (mix : Spread σ id X C) (cost : 0 ≤ C) (U : Finset X)
    (A : Blocks X B) (dis : Disjoint ({a,b} : Finset X) {c,d}) (ab : a ≠ b) (cd : c ≠ d) :
    prob σ (fun g => g⁻¹ • a ∈ U ∧ g⁻¹ • b ∈ U ∧
      g⁻¹ • c ∈ A.domain ∧ g⁻¹ • d ∈ A.part (g⁻¹ • c)) ≤
      ((U.card:ℝ)^2*(Fintype.card X*B:ℝ))*(C*(Fintype.card X:ℝ)^(-4:ℝ)) := by
  let V := merge (pairs U U) (nearPairs A)
  have q : (V.card:ℝ) ≤ (U.card:ℝ)^2*(Fintype.card X*B:ℝ) := by
    rw [pow_two]
    exact_mod_cast (mergeSize (pairs U U) (nearPairs A)).trans
      (Nat.mul_le_mul (pairsSize U U) ((nearSize A).trans (Nat.mul_le_mul_right _ (card_le_univ _))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right q (by positivity))
  have sz : (({a,b} : Finset X) ∪ {c,d}).card = 4 := by
    rw [card_union_of_disjoint dis]
    simp [ab,cd]
  have h := mix.hits cost V (v:=4) (by decide) sz
  rw [Nat.cast_ofNat] at h
  refine le_trans ?_ h
  apply probMono
  rintro g ⟨e,f,s,t⟩
  have y : ({g⁻¹ • a,g⁻¹ • b} : Finset X) ∈ pairs U U :=
    mem_biUnion.mpr ⟨_,e,mem_image.mpr ⟨_,f,rfl⟩⟩
  have z : ({g⁻¹ • c,g⁻¹ • d} : Finset X) ∈ nearPairs A :=
    mem_biUnion.mpr ⟨_,s,mem_image.mpr ⟨_,t,rfl⟩⟩
  refine mem_biUnion.mpr ⟨_,y,mem_image.mpr ⟨_,z,?_⟩⟩
  simp only [move,id_eq,image_union,image_insert,image_singleton]

end Ten.Markers
end

/-!
## Hits in different blocks

A successful index gives a test point and a point in a block.
Discard every index whose block was hit more than once. Different
surviving indices now impose restrictions on disjoint blocks.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

variable {G X : Type*} [Group G] [MulAction G X] {B : ℕ}
    {A : Blocks X B} {U E : Finset X} {a s : G} {x y : X}

def post (a s : G) (x : X) := s⁻¹ • (a⁻¹ • x)

def marked (A : Blocks X B) (U E : Finset X) (a s : G) :=
  U.filter fun x => s⁻¹ • x ∈ E ∧ post a s x ∈ A.domain

def repeats (A : Blocks X B) (U E : Finset X) (a s : G) :=
  (U ×ˢ U).filter fun r =>
    r.1 ≠ r.2 ∧ r.1 ∈ marked A U E a s ∧ r.2 ∈ marked A U E a s ∧
      post a s r.2 ∈ A.part (post a s r.1)

def singleHits (A : Blocks X B) (U E : Finset X) (a s : G) :=
  marked A U E a s \ (repeats A U E a s).image Prod.fst

theorem countSingle (A : Blocks X B) (U E : Finset X) (a s : G) :
    (marked A U E a s).card ≤ (singleHits A U E a s).card+(repeats A U E a s).card :=
  (card_le_card_sdiff_add_card (s:=marked A U E a s)
    (t:=(repeats A U E a s).image Prod.fst)).trans (Nat.add_le_add_left card_image_le _)

theorem singleMarked (hx : x ∈ singleHits A U E a s) : x ∈ marked A U E a s :=
  (mem_sdiff.mp hx).1

theorem singlePart (hx : x ∈ singleHits A U E a s) : post a s x ∈ A.domain :=
  (mem_filter.mp (singleMarked hx)).2.2

theorem disjointHit (hx : x ∈ singleHits A U E a s)
    (hy : y ∈ singleHits A U E a s) (ne : x ≠ y) :
    Disjoint (A.part (post a s x)) (A.part (post a s y)) := by
  apply disjoint_left.mpr
  intro z u v
  have eq := (A.same _ (singlePart hx) z u).symm.trans (A.same _ (singlePart hy) z v)
  have e : post a s y ∈ A.part (post a s x) := by rw [eq];exact A.belongs _ (singlePart hy)
  apply (mem_sdiff.mp hx).2
  refine mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,
    ne,singleMarked hx,singleMarked hy,e⟩,rfl⟩
  · exact (mem_filter.mp (singleMarked hx)).1
  · exact (mem_filter.mp (singleMarked hy)).1

def expandedSet (A : Blocks X B) (U E : Finset X) (a s : G) :=
  (singleHits A U E a s).biUnion fun x => A.part (post a s x)

theorem expandedCard (A : Blocks X B) (U E : Finset X) (a s : G) :
    (expandedSet A U E a s).card = (singleHits A U E a s).card*B := by
  unfold expandedSet
  rw [card_biUnion]
  · rw [sum_congr (s₂:=singleHits A U E a s) (g:=fun _ => B) rfl
      (fun x hx => A.size _ (singlePart hx)),sum_const,smul_eq_mul]
  exact fun _ hx _ hy ne => disjointHit hx hy ne

theorem expandRigid {C : Finset G} (p : Rigid A C) {g h : G} (hg : g ∈ C) (hh : h ∈ C)
    (eq : ∀ z ∈ singleHits A U E a s, g • ((a*s)⁻¹ • z) = h • ((a*s)⁻¹ • z)) :
    equalAt g h (expandedSet A U E a s) := by
  intro y hy
  obtain ⟨z,hz,mem⟩ := mem_biUnion.mp hy
  have e := eq z hz
  rw [mul_inv_rev,mul_smul] at e
  exact p g hg h hh _ (singlePart hz) e _ mem

end Ten.Markers
end

/-!
## Counting ordered pairs in the exceptional sets

The estimate for a typical pair is multiplied by the square of the
size of the set. One or two exceptional positions in each row cost
only a linear factor. This works for the diagonal and for pairs of
edges sharing a vertex.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three


variable {G X : Type*} [Fintype G] {σ : Law G} {U : Finset X} {C D : ℝ}

theorem rowSum {f : X → ℝ} (b : X) (d : 0 ≤ D)
    (h : ∀ y ∈ U, f y ≤ C + chance (b = y)*D) :
    ∑ y ∈ U, f y ≤ U.card*C+D := by
  have t := sum_le_sum h
  rw [sum_add_distrib,← sum_mul,singleSum,sum_const,nsmul_eq_mul] at t
  refine t.trans (add_le_add le_rfl ?_)
  by_cases e : b ∈ U
  · simp [chance,e]
  simp [chance,e,d]

theorem rowSumTwo {f : X → ℝ} (b c : X) (d : 0 ≤ D)
    (h : ∀ y ∈ U, f y ≤ C + chance (b = y)*D+chance (c = y)*D) :
    ∑ y ∈ U, f y ≤ U.card*C+2*D := by
  have t := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,
    singleSum,singleSum,sum_const,nsmul_eq_mul] at t
  refine t.trans ?_
  by_cases e : b ∈ U <;> by_cases f : c ∈ U <;>
    simp only [chance,e,f,ite_true,ite_false] <;> linarith only [d]

theorem orderedSum (F : X → X → G → Prop)
    (h : ∀ x ∈ U, ∑ y ∈ U, prob σ (F x y) ≤ C) :
    mean σ (fun g =>
      (((U ×ˢ U).filter fun r => F r.1 r.2 g).card:ℝ)) ≤ U.card*C := by
  rw [meanCount σ (U ×ˢ U) (fun r g => F r.1 r.2 g),sum_product]
  have t := sum_le_sum h
  rwa [sum_const,nsmul_eq_mul] at t

theorem cardSquared (U : Finset X) (p : X → Prop) :
    ((U.filter p).card:ℝ)^2 =
      (((U ×ˢ U).filter fun r => p r.1 ∧ p r.2).card:ℝ) := by
  have eq : (U ×ˢ U).filter (fun r => p r.1 ∧ p r.2) = U.filter p ×ˢ U.filter p := by
    ext
    simp only [mem_filter,mem_product]
    tauto
  rw [eq,card_product,Nat.cast_mul,pow_two]


end Ten.Markers
end

#print axioms Ten.Markers.meanCount
#print axioms Ten.Markers.pairsLower
#print axioms Ten.Markers.twoHits
#print axioms Ten.Markers.fourHits
#print axioms Ten.Markers.expandedCard
#print axioms Ten.Markers.expandRigid
#print axioms Ten.Markers.rowSumTwo
#print axioms Ten.Markers.orderedSum
