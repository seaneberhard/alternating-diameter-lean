import Ten.MarkerGrowth
import Ten.CommonFamilies

/-!
# Reading a product using a family of disjoint blocks

Two words agreeing at a given letter must agree on its entire block.
The only requirement on the block system is the implication expressed
by expands. In particular no common cyclic permutation is required.
-/

open Finset
open scoped Classical
noncomputable section
namespace Ten.Markers
variable {G X : Type*} [Group G] [MulAction G X]

structure Rows (G X : Type*) [Group G] [MulAction G X]
    (R : Filtration G) (C : Finset G) (F : Finset X) (m u : ℕ) where
  I : Finset ℕ
  count : m ≤ I.card
  r : ℕ → G
  Z : ℕ → Finset X
  cheap : ∀ i ∈ I, ∀ q ∈ C, ∀ g ∈ C, r i * (q⁻¹ * g) * (r i)⁻¹ ∈ R.ball 1
  later : ∀ i ∈ I, ∀ j ∈ I, i < j → ∀ x ∈ Z i, (r j)⁻¹ • x ∈ F
  expands : ∀ i ∈ I, ∃ U : Finset X, u ≤ U.card ∧
    ∀ a ∈ C, ∀ b ∈ C, (∀ x ∈ Z i, a • ((r i)⁻¹ • x) = b • ((r i)⁻¹ • x)) →
      ∀ y ∈ U, a • y = b • y

variable {R : Filtration G} {C B : Finset G} {F : Finset X} {m u k : ℕ}

theorem readOrGrow (T : Rows G X R C F m u)
    (sub : B ⊆ C) (hb : B.Nonempty) (common : Agree B F) (k : ℕ) :
    (∃ P : Finset G, k^m ≤ P.card ∧ ∀ g ∈ P, g ∈ R.ball m) ∨
      ∃ B' ⊆ B, B.card ≤ k * B'.card ∧ ∃ U : Finset X, u ≤ U.card ∧ Agree B' U := by
  obtain ⟨q,hq⟩ := hb
  let v : ℕ → G → G := fun i g => T.r i * (q⁻¹ * g) * (T.r i)⁻¹
  let A : ℕ → Finset G := fun i => B.image (v i)
  by_cases step : ∀ i ∈ T.I, k ≤ ((A i).image (read (T.Z i))).card
  · left
    obtain ⟨J,inc,sz⟩ := exists_subset_card_eq T.count
    rw [← sz]
    apply read_product R J T.Z A k _ _ (fun i e => step i (inc e))
    · intro i hi g hg
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
      exact T.cheap i (inc hi) q (sub hq) x (sub hx)
    · intro i hi j hj lt g hg x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
      simp only [v,mul_smul,common y hy q hq _ (T.later i (inc hi) j (inc hj) lt x hx),
        inv_smul_smul,smul_inv_smul]
  · right
    push Not at step
    obtain ⟨i,hi,hsmall⟩ := step
    let key : G → (↥(T.Z i) → X) := read (T.Z i) ∘ v i
    have img : (B.image key).card < k := by simpa only [A,image_image] using hsmall
    let fibre := fun y => B.filter (fun g => key g = y)
    have ne : (B.image key).Nonempty := ⟨key q,mem_image_of_mem _ hq⟩
    obtain ⟨y,_,best⟩ := exists_max_image (B.image key) (fun z => (fibre z).card) ne
    have hsize : B.card ≤ k * (fibre y).card := by
      rw [Nat.mul_comm]
      exact (B.card_le_mul_card_image (f:=key) _ best).trans (Nat.mul_le_mul_left _ img.le)
    obtain ⟨U,hu,expand⟩ := T.expands i hi
    refine ⟨fibre y,filter_subset _ _,hsize,U,hu,?_⟩
    intro a ha b h Y hY
    refine expand a (sub (mem_filter.mp ha).1) b (sub (mem_filter.mp h).1) ?_ Y hY
    intro x hx
    have eq := congrFun ((mem_filter.mp ha).2.trans (mem_filter.mp h).2.symm)
      (⟨x,hx⟩ : ↥(T.Z i))
    change v i a • x = v i b • x at eq
    simp only [v,mul_smul] at eq
    exact (MulAction.injective q⁻¹) ((MulAction.injective (T.r i)) eq)

theorem readMany (w : ℕ → ℕ) (m L : ℕ) (hk : 0 < k) (size : k^L < C.card)
    (hF : w 0 ≤ F.card) (start : Agree C F)
    (stop : ∀ B ⊆ C, ∀ E : Finset X, w L ≤ E.card → Agree B E → B.card ≤ 1)
    (supply : ∀ i < L, ∀ E : Finset X, w i ≤ E.card → E.card < w L →
      Nonempty (Rows G X R C E m (w (i+1)))) :
    ∃ P : Finset G, k^m ≤ P.card ∧ ∀ g ∈ P, g ∈ R.ball m := by
  by_contra fail
  have claim : ∀ i ≤ L, ∃ B ⊆ C, ∃ E : Finset X, w i ≤ E.card ∧
      Agree B E ∧ k^(L-i) < B.card := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨C,Subset.rfl,F,hF,start,by simpa using size⟩
    | succ i ih =>
      intro hi
      obtain ⟨B,sub,E,he,ag,hb⟩ := ih (by omega)
      have e : E.card < w L := by
        by_contra! large
        have one : 1 ≤ k^(L-i) := pow_pos hk _
        exact hb.not_ge ((stop B sub E large ag).trans one)
      obtain ⟨T⟩ := supply i (by omega) E he e
      have ne : B.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hb)
      obtain ⟨B',sub',larger,U,hu,agree⟩ := (readOrGrow T sub ne ag k).resolve_left fail
      refine ⟨B',sub'.trans sub,U,hu,agree,?_⟩
      rw [show L-i = (L-(i+1))+1 by omega,pow_succ'] at hb
      exact lt_of_mul_lt_mul_left' (lt_of_lt_of_le hb larger)
  obtain ⟨S,sub,E,he,ag,hsize⟩ := claim L le_rfl
  rw [Nat.sub_self,pow_zero] at hsize
  exact (not_lt.mpr (stop S sub E he ag)) hsize

end Ten.Markers
end

/-!
## Points determining disjoint blocks

A set of k blocks is determined by the images of k points. We use
this twice, first to make the markers and then to find a large class
of words agreeing on the initial set.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

structure Blocks (X : Type*) (B : ℕ) where
  domain : Finset X
  part : X → Finset X
  belongs : ∀ x ∈ domain, x ∈ part x
  inside : ∀ x ∈ domain, part x ⊆ domain
  size : ∀ x ∈ domain, (part x).card = B
  same : ∀ x ∈ domain, ∀ y ∈ part x, part y = part x

variable {G X : Type*} [Group G] [MulAction G X]
    {B k : ℕ} {C : Finset G} {g h : G} {Z U : Finset X}

def equalAt (g h : G) (Z : Finset X) : Prop := ∀ x ∈ Z, g • x = h • x
def determines (C : Finset G) (Z U : Finset X) : Prop :=
  ∀ g ∈ C, ∀ h ∈ C, equalAt g h Z → equalAt g h U
def Rigid (A : Blocks X B) (C : Finset G) : Prop :=
  ∀ g ∈ C, ∀ h ∈ C, ∀ x ∈ A.domain, g • x = h • x → equalAt g h (A.part x)

def pins (C : Finset G) (U : Finset X) (k : ℕ) : Prop :=
  ∃ Z : Finset X, Z.card ≤ k ∧ determines C Z U

theorem pins.empty (C : Finset G) : pins (X:=X) C ∅ 0 :=
  ⟨∅,by simp,fun _ _ _ _ h => h⟩

theorem pins.add {V : Finset X} {l : ℕ} (u : pins C U k) (v : pins C V l) :
    pins C (U ∪ V) (k+l) := by
  obtain ⟨S,s,d⟩ := u
  obtain ⟨T,t,e⟩ := v
  refine ⟨S ∪ T,(card_union_le _ _).trans (Nat.add_le_add s t),?_⟩
  intro a ha b hb h x hx
  rcases mem_union.mp hx with z|z
  · exact d a ha b hb (fun _ m => h _ (mem_union.mpr (.inl m))) x z
  · exact e a ha b hb (fun _ m => h _ (mem_union.mpr (.inr m))) x z

theorem Rigid.single {A : Blocks X B} (p : Rigid A C) {x : X} (hx : x ∈ A.domain) :
    pins C (A.part x) 1 :=
  ⟨{x},by simp,fun a ha b hb h => p a ha b hb x hx (h x (by simp))⟩

variable [Fintype X] {A : Blocks X B}

def agreeSet (g h : G) : Finset X := univ.filter fun x : X => g • x = h • x

theorem groupBlocks (p : Rigid A C) (hg : g ∈ C) (hh : h ∈ C)
    (room : (agreeSet (X:=X) g h).card + k*B ≤ A.domain.card) :
    ∃ U : Finset X, U.card = k*B ∧ pins C U k ∧ (∀ x ∈ U, g • x ≠ h • x) ∧
      ∀ x ∈ U, A.part x ⊆ U := by
  induction k with
  | zero =>
    exact ⟨∅,by simp,pins.empty C,by simp,by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at room
    by_cases pos : 0 < B
    · obtain ⟨U,sz,key,off,full⟩ := ih (by omega)
      have small := card_union_le (agreeSet (X:=X) g h) U
      obtain ⟨x,dx,hx⟩ := exists_mem_notMem_of_card_lt_card
        (show (agreeSet g h ∪ U).card < A.domain.card by omega)
      have miss : x ∉ U := fun e => hx (mem_union.mpr (.inr e))
      have diff : g • x ≠ h • x := fun e => hx (mem_union.mpr (.inl
        (mem_filter.mpr ⟨mem_univ _,e⟩)))
      have sep : Disjoint U (A.part x) := by
        apply disjoint_left.mpr
        intro y s t
        have hxy := A.same x dx y t
        exact (miss (full y s (by rw [hxy];exact A.belongs x dx))).elim
      refine ⟨U ∪ A.part x,?_,key.add (p.single dx),?_,?_⟩
      · rw [card_union_of_disjoint sep,sz,A.size x dx,Nat.succ_mul]
      · intro y hy
        rcases mem_union.mp hy with z|z
        · exact off y z
        intro e
        exact diff (p g hg h hh y (A.inside _ dx z) e _ (by rw [A.same x dx y z];exact A.belongs x dx))
      intro y hy
      rcases mem_union.mp hy with z|z
      · exact (full _ z).trans subset_union_left
      rw [A.same x dx y z]
      exact subset_union_right
    have e : B = 0 := by omega
    refine ⟨∅,by simp [e],⟨∅,by simp,fun _ _ _ _ z => z⟩,by simp,by simp⟩

end Ten.Markers
end

/-!
## Fixing earlier positions

At stage i at most ik letters determine the earlier blocks. A
collision of words at these letters supplies a new quotient fixing
the earlier sets and moving every letter in the new set.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Markers
open Ten.Three

variable {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    {B k m : ℕ} {C : Finset G} {A : Blocks X B} {U : Finset X}

theorem largeClass [Nonempty X] (hc : C.Nonempty) (p : pins C U k) :
    ∃ D ⊆ C, C.card ≤ (Fintype.card X)^k * D.card ∧ Agree D U := by
  obtain ⟨Z,z,h⟩ := p
  let f : G → (Z → X) := read Z
  let fibre (y : Z → X) := C.filter fun a => f a = y
  have ne := hc.image f
  obtain ⟨y,_,best⟩ := exists_max_image (C.image f) (fun t => (fibre t).card) ne
  refine ⟨fibre y,filter_subset _ _,?_,?_⟩
  · have b : (C.image f).card ≤ Fintype.card X ^ k := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_fun,Fintype.card_coe]
      exact Nat.pow_le_pow_right Fintype.card_pos z
    rw [mul_comm]
    exact (C.card_le_mul_card_image (f:=f) _ best).trans (Nat.mul_le_mul_left _ b)
  intro a ha b hb
  obtain ⟨s,e⟩ := mem_filter.mp ha
  obtain ⟨t,w⟩ := mem_filter.mp hb
  exact h _ s _ t fun x hx => congrFun (e.trans w.symm) ⟨x,hx⟩

theorem pinCollision [Nonempty X] (hc : Fintype.card X ^ k < C.card)
    (p : pins C U k) : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ equalAt a b U := by
  have non := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
  obtain ⟨D,sub,sz,agree⟩ := largeClass non p
  have big : 1 < D.card := by
    by_contra! small
    exact hc.not_ge (sz.trans (by simpa only [mul_one] using Nat.mul_le_mul_left (Fintype.card X ^ k) small))
  obtain ⟨g,hg,h,hh,ne⟩ := one_lt_card.mp big
  exact ⟨g,sub hg,h,sub hh,ne,agree _ hg _ hh⟩

structure Probes (C : Finset G) (X : Type*) [MulAction G X] (m L : ℕ) where
  a : ℕ → G
  U : ℕ → Finset X
  fromPair : ∀ i < m, ∃ g ∈ C, ∃ h ∈ C, a i = g⁻¹*h
  size : ∀ i < m, (U i).card = L
  off : ∀ i < m, ∀ x ∈ U i, a i • x ≠ x
  fixes : ∀ i j, i < j → j < m → ∀ x ∈ U i, a j • x = x

theorem markers [Nonempty X] (p : Rigid A C)
    (space : ∀ g ∈ C, ∀ h ∈ C, g ≠ h →
      (agreeSet (X:=X) g h).card + k*B ≤ A.domain.card)
    (size : Fintype.card X ^ (m*k) < C.card) :
    ∃ P : Probes C X m (k*B), pins C ((range m).biUnion P.U) (m*k) ∧
      ∀ i < m, pins C (P.U i) k := by
  induction m with
  | zero =>
    let P : Probes C X 0 (k*B) := ⟨fun _ => 1,fun _ => ∅,by simp,by simp,by simp,by simp⟩
    exact ⟨P,by simpa using pins.empty (X:=X) C,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at size
    have low : Fintype.card X ^ (m*k) < C.card :=
      lt_of_le_of_lt (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_add_right _ _)) size
    obtain ⟨P,u,sub⟩ := ih low
    obtain ⟨g,hg,h,hh,diff,eq⟩ := pinCollision low u
    obtain ⟨W,sz,det,off,_⟩ := groupBlocks p hg hh (space g hg h hh diff)
    let a (i : ℕ) := if i = m then g⁻¹*h else P.a i
    let U (i : ℕ) := if i = m then W else P.U i
    have left (i : ℕ) (hi : i < m) : U i = P.U i := ite_eq_right hi.ne
    have right (i : ℕ) (hi : i < m) : a i = P.a i := ite_eq_right hi.ne
    have same : (range m).biUnion U = (range m).biUnion P.U :=
      biUnion_congr rfl fun i hi => left i (mem_range.mp hi)
    have stage (i : ℕ) (hi : i < m+1) : pins C (U i) k := by
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
      · simpa only [U,ite_true] using det
      rw [left i lt]
      exact sub _ lt
    have all : pins C ((range (m+1)).biUnion U) ((m+1)*k) := by
      rw [range_add_one,biUnion_insert,same,union_comm,Nat.succ_mul]
      exact u.add (stage m (by omega))
    refine ⟨⟨a,U,?_,?_,?_,?_⟩,all,stage⟩
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
      · exact ⟨g,hg,h,hh,by simp [a]⟩
      rw [right i lt]
      exact P.fromPair _ lt
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
      · simpa [U] using sz
      rw [left i lt]
      exact P.size _ lt
    · intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
      · simp only [a,U,ite_true]
        intro x hx f
        rw [mul_smul,inv_smul_eq_iff] at f
        exact off x hx f.symm
      rw [left i lt,right i lt]
      exact P.off _ lt
    intro i j lt hj
    have a' : i < m := by omega
    rw [left i a']
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|e
    · intro x hx
      have s := eq _ (mem_biUnion.mpr ⟨i,mem_range.mpr a',hx⟩)
      simp only [a,ite_true,mul_smul,← s,inv_smul_smul]
    rw [right j e]
    exact P.fixes i j lt e

end Ten.Markers
end

#print axioms Ten.Markers.readOrGrow
#print axioms Ten.Markers.readMany
#print axioms Ten.Markers.groupBlocks
#print axioms Ten.Markers.largeClass
#print axioms Ten.Markers.markers
