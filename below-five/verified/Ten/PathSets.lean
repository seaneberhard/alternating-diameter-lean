import Ten.LongCube
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Intermediate points of a long line

Expose the first and middle groups. For a fixed output cube Y,
every intermediate point is in a small orbit meeting Y. We count
only the intermediate points outside the input cube.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G X : Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X]
    {P Q R : Subgroup G} {x y : X} {S T : Finset X} {b c : G} {K : ℝ}

omit [Fintype X] in
theorem patchEq (hb : b ∈ Q) (x : X) : patch Q (b • x) = patch Q x := by
  ext y
  constructor
  · intro h
    obtain ⟨g,hg,rfl⟩ := memPatch.mp h
    exact memPatch.mpr ⟨g*b,Q.mul_mem hg hb,mul_smul _ _ _⟩
  · intro h
    obtain ⟨g,hg,rfl⟩ := memPatch.mp h
    exact memPatch.mpr ⟨g*b⁻¹,Q.mul_mem hg (Q.inv_mem hb),by rw [mul_smul,inv_smul_smul]⟩

def fan (Q : Subgroup G) (K : ℝ) (T : Finset X) :=
  (T.filter fun y => ((patch Q y).card:ℝ) ≤ K).biUnion (patch Q)

omit [Fintype X] in
theorem fanCard (Q : Subgroup G) (T : Finset X) (hk : 0 ≤ K) :
    ((fan Q K T).card:ℝ) ≤ T.card*K := by
  let A := T.filter fun y => ((patch Q y).card:ℝ) ≤ K
  refine (unionBound A (patch Q) K (fun _ e => (mem_filter.mp e).2)).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hk

omit [Fintype X] in
theorem fanMem (hb : b ∈ Q) (small : ((patch Q x).card:ℝ) ≤ K)
    (inT : b • x ∈ T) : x ∈ fan Q K T := by
  refine mem_biUnion.mpr ⟨b • x,mem_filter.mpr ⟨inT,?_⟩,?_⟩
  · rwa [patchEq hb]
  · rw [patchEq hb]
    exact patchSelf Q x

def middleBad (Q R : Subgroup G) (X : Type*) [Fintype X] [MulAction G X] (K : ℝ) (c : G) :=
  largeOrbits R X K ∪ fixedSet X c ∪ move c⁻¹ (largeOrbits Q X K)

theorem middleSize {D : G → Prop} (q : Cut Q X K) (r : Cut R X K)
    (low : Low D X) (dc : D c) :
    ((middleBad Q R X K c).card:ℝ) ≤ 4e-12*Fintype.card X := by
  have left := cardU (largeOrbits R X K) (fixedSet X c)
  have both := cardU (largeOrbits R X K ∪ fixedSet X c) (move c⁻¹ (largeOrbits Q X K))
  rw [moveCard] at both
  unfold middleBad
  unfold Cut at q r
  linarith only [left,both,q,r,low c dc,Nat.cast_nonneg (α:=ℝ) (Fintype.card X)]

theorem middleGood (h : x ∉ middleBad Q R X K c) :
    (((patch R x).card:ℝ) ≤ K ∧ c • x ≠ x) ∧ ((patch Q (c • x)).card:ℝ) ≤ K := by
  simp only [middleBad,mem_union,not_or,memMove,inv_inv] at h
  exact ⟨⟨smallOfNot h.1.1,moved h.1.2⟩,smallOfNot h.2⟩

theorem pairUnion (r : Ab2 R) (hc : c ∈ R)
    (h : ∀ x ∈ S, x ∉ middleBad Q R X K c) :
    ∃ k, enlarge c S ∈ covers R X K 1 k ∧ (enlarge c S).card = 2*k := by
  refine edgeCover r hc (Stable.enlarge_self (r.mul hc) _) ?_
  intro y hy
  rcases mem_union.mp hy with m|m
  · exact (middleGood (h _ m)).1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  obtain ⟨size,ne⟩ := (middleGood (h _ hx)).1
  rw [patchEq hc]
  exact ⟨size,fun e => ne (MulAction.injective c e)⟩

theorem inFan (hb : b ∈ Q) (h : ∀ x ∈ S, x ∉ middleBad Q R X K c) :
    enlarge c S \ S ⊆ fan Q K (move (b*c) S) := by
  intro y hy
  obtain ⟨m,e⟩ := mem_sdiff.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ((mem_union.mp m).resolve_left e)
  refine fanMem hb (middleGood (h _ hx)).2 ?_
  exact mem_image.mpr ⟨_,hx,mul_smul _ _ _⟩

def candidates (Q : Subgroup G) (K : ℝ) (S T : Finset X) (k : ℕ) :=
  ((fan Q K T).powersetCard (2*k-2048)).image (S ∪ ·)

omit [Fintype X] in
theorem candidatesCard (Q : Subgroup G) (S : Finset X) (k : ℕ)
    (hk : 0 ≤ K) (sz : T.card = 2048) :
    ((candidates Q K S T k).card:ℝ) ≤ (2048*K)^(2*k-2048) := by
  have cap := fanCard Q T hk
  rw [sz,Nat.cast_ofNat] at cap
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) cap (2*k-2048))
  rw [← Nat.cast_pow]
  apply Nat.cast_le.mpr
  unfold candidates
  refine card_image_le.trans ?_
  rw [card_powersetCard]
  exact Nat.choose_le_pow _ _

theorem pairCandidates (r : Ab2 R) (hb : b ∈ Q) (hc : c ∈ R)
    (h : ∀ x ∈ S, x ∉ middleBad Q R X K c) (sz : S.card = 2048) :
    ∃ k ∈ Icc 1024 2048, ∃ U ∈ candidates Q K S (move (b*c) S) k,
      U ∈ covers R X K 1 k ∧ U.card = 2*k := by
  obtain ⟨k,t,e⟩ := pairUnion r hc h
  have sub : S ⊆ enlarge c S := subset_union_left
  have lo := card_le_card sub
  have hi := card_enlarge c S
  refine ⟨k,mem_Icc.mpr (by omega),_,?_,t,e⟩
  refine mem_image.mpr ⟨enlarge c S \ S,mem_powersetCard.mpr ⟨inFan hb h,?_⟩,?_⟩
  · rw [card_sdiff_of_subset sub,sz,e]
  · rw [union_comm,sdiff_union_of_subset sub]

end Ten.Three
end

/-!
## A witness to failure of a line test

First let the active factor be the right factor. The subgroup of
the first group centralizing the product supplies an input cube S.
Commutation makes the output a cube of the first group as well.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G X : Type*} [Group G] {P Q R : Subgroup G} {D : G → Prop}
    {b c : G} {K : ℝ}

def centralPart (P : Subgroup G) (g : G) : Subgroup G where
  carrier := {a | a ∈ P ∧ Commute a g}
  one_mem' := ⟨P.one_mem,Commute.one_left _⟩
  mul_mem' h k := ⟨P.mul_mem h.1 k.1,h.2.mul_left k.2⟩
  inv_mem' h := ⟨P.inv_mem h.1,h.2.inv_left⟩

theorem centralSub (P : Subgroup G) (g : G) : centralPart P g ≤ P :=
  fun _ h => h.1

theorem Ab2.restrict (p : Ab2 P) (sub : Q ≤ P) : Ab2 Q where
  sq _ h := p.sq _ (sub h)
  cm _ h _ k := p.cm _ (sub h) _ (sub k)

def Active (D : G → Prop) (P Q R : Subgroup G) :=
  ∃ T : Finset G, 10^6 < T.card ∧ (∀ g ∈ T, g ∈ P) ∧ Separated D T ∧
    ∃ b ∈ Q, ∃ c ∈ R, D c ∧ ∀ g ∈ T, Commute g (b*c)

variable [Fintype G] [Fintype X] [MulAction G X]

def allCubes (P : Subgroup G) (X : Type*) [Fintype X] [MulAction G X] :=
  univ.biUnion fun x : X => tiles P x 11

theorem allCubesCard (p : Ab2 P) :
    ((allCubes P X).card:ℝ) ≤ (Fintype.card X:ℝ)^12 := by
  have sz := card_biUnion_le_card_mul (univ : Finset X) (fun x => tiles P x 11)
    (Fintype.card X ^ 11) (fun x _ => (tilesCard p x 11).trans
      (Nat.pow_le_pow_left (card_le_univ (patch P x)) 11))
  rw [card_univ,mul_comm,← pow_succ] at sz
  exact_mod_cast sz

def PathEvent (P Q R : Subgroup G) (X : Type*) [Fintype X] [MulAction G X] (K : ℝ) :=
  ∃ S ∈ allCubes P X, ∃ T ∈ allCubes P X, T.card = 2048 ∧
    ∃ k ∈ Icc 1024 2048, ∃ U ∈ candidates Q K S T k,
      U ∈ covers R X K 1 k ∧ U.card = 2*k

theorem Active.witness (h : Active D P Q R) (hn : 0 < Fintype.card X)
    (low : Low D X) (p : Ab2 P) (r : Ab2 R) (cq : Cut Q X K) (cr : Cut R X K) :
    PathEvent P Q R X K := by
  obtain ⟨T,many,sub,sep,b,hb,c,hc,dc,cm⟩ := h
  have inc := centralSub P (b*c)
  have fine (g : G) (hg : g ∈ T) : g ∈ centralPart P (b*c) := ⟨sub g hg,cm g hg⟩
  obtain ⟨x,S,s,size,good⟩ := longTile (p.restrict inc) low hn many fine sep
    (middleSize cq cr low dc)
  have sx : S ∈ allCubes P X := mem_biUnion.mpr ⟨_,mem_univ _,tilesMono inc s⟩
  have sy : move (b*c) S ∈ allCubes P X :=
    mem_biUnion.mpr ⟨_,mem_univ _,moveTiles inc (fun _ e => e.2.symm) s⟩
  exact ⟨_,sx,_,sy,(moveCard _ _).trans size,pairCandidates r hb hc good size⟩

end Ten.Three
end

#print axioms Ten.Three.candidatesCard
#print axioms Ten.Three.pairCandidates
#print axioms Ten.Three.allCubesCard
#print axioms Ten.Three.Active.witness
