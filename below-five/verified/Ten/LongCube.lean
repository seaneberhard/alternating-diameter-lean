import Ten.CommonFamilies

/-!
# Growing a cube inside an orbit

The invariant in the doubling step says that any element taking
the base point into the cube preserves the cube. Thus translating
the base point outside the cube gives a disjoint translate.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    {P Q : Subgroup G} {S T : Finset X} {x : X} {a b : G} {d : ℕ}

def FullAt (P : Subgroup G) (x : X) (S : Finset X) : Prop :=
  ∀ g ∈ P, g • x ∈ S → Stable g S

omit [Fintype G] in
theorem growFull (p : Ab2 P) (h : FullAt P x S) (ha : a ∈ P) :
    FullAt P x (enlarge a S) := by
  intro b hb e
  have k := p.cm _ hb _ ha
  rcases mem_union.mp e with u|u
  · exact (h _ hb u).extend k
  have t : (a*b) • x ∈ S := by
    rw [mul_smul,← p.inv ha]
    exact memMove.mp u
  have m := (h _ (P.mul_mem ha hb) t).extend ((Commute.refl a).mul_left k)
  intro y hy
  have s := Stable.enlarge_self (p.mul ha) S _ (m y hy)
  rwa [← mul_smul,← mul_assoc,p.mul ha,one_mul] at s

theorem apartFull (p : Ab2 P) (h : FullAt P x S) (s : S ⊆ patch P x)
    (ha : a ∈ P) (outside : a • x ∉ S) : Disjoint S (move a S) := by
  apply disjoint_left.mpr
  intro y hy inMove
  obtain ⟨z,hz,rfl⟩ := mem_image.mp inMove
  obtain ⟨b,hb,rfl⟩ := memPatch.mp (s hz)
  have m := h b hb hz _ hy
  rw [← mul_smul,(p.cm _ hb _ ha).eq,mul_smul,← mul_smul b,p.mul hb,one_smul] at m
  exact outside m

theorem fullTile (p : Ab2 P) (d : ℕ) (big : 2^d ≤ (patch P x).card) :
    ∃ S ∈ tiles P x d, S.card = 2^d ∧ FullAt P x S := by
  induction d with
  | zero =>
    refine ⟨{x},by simp [tiles],by simp,?_⟩
    intro a _ ha y hy
    rwa [mem_singleton.mp hy]
  | succ d ih =>
    rw [pow_succ] at big
    obtain ⟨S,t,card,f⟩ := ih (by omega)
    have pos : 0 < 2^d := by positivity
    obtain ⟨y,hy,miss⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (patch P x).card by omega)
    obtain ⟨a,ha,rfl⟩ := memPatch.mp hy
    have dis := apartFull p f (tilesInside t) ha miss
    refine ⟨_,tilesStep t ha,?_,growFull p f ha⟩
    change (S ∪ move a S).card = _
    rw [card_union_of_disjoint dis,moveCard,card,pow_succ,mul_two]

omit [Fintype G] in
theorem moveExtend (h : Commute a b) (S : Finset X) :
    move a (enlarge b S) = enlarge b (move a S) := by
  rw [turnEnlarge,MulAut.conj_apply,h.eq,mul_inv_cancel_right]

theorem moveTiles (sub : P ≤ Q) (cm : ∀ b ∈ P, Commute a b)
    (tile : S ∈ tiles P x d) : move a S ∈ tiles Q (a • x) d := by
  induction d generalizing S with
  | zero =>
    rw [tiles,mem_singleton] at tile
    simp [tile,move,tiles]
  | succ d ih =>
    rw [tiles] at tile
    obtain ⟨T,hT,m⟩ := mem_biUnion.mp tile
    obtain ⟨b,hb,rfl⟩ := memExtensions.mp m
    rw [moveExtend (cm _ hb)]
    exact tilesStep (ih hT) (sub hb)

theorem tilesMono (sub : P ≤ Q) (tile : S ∈ tiles P x d) : S ∈ tiles Q x d := by
  simpa [move] using moveTiles (a:=1) sub (fun _ _ => Commute.one_left _) tile

end Ten.Three
end

/-!
## Translating a cube away from exceptional points

The average size of the inverse image of a bad set under an orbit
map is determined by double counting. On a single orbit this size
is constant, so a union bound suffices for every cube in that orbit.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    {P : Subgroup G} {S T B : Finset X} {x y : X} {a : G} {d : ℕ}

def trouble (P : Subgroup G) (B : Finset X) (x : X) :=
  univ.filter fun g : P => g.val • x ∈ B

theorem troubleConstant (B : Finset X) (hy : y ∈ patch P x) :
    (trouble P B y).card ≤ (trouble P B x).card := by
  obtain ⟨a,ha,rfl⟩ := memPatch.mp hy
  let t : P := ⟨a,ha⟩
  apply card_le_card_of_injOn (fun g : P => g*t)
  · intro g hg
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change (g.val*a) • x ∈ B
    rw [mul_smul]
    exact (mem_filter.mp hg).2
  · intro g _ k _ e
    exact mul_right_cancel e

theorem translateAway (inside : S ⊆ patch P x)
    (small : S.card*(trouble P B x).card < Fintype.card P) :
    ∃ a ∈ P, ∀ y ∈ move a S, y ∉ B := by
  have bound := card_biUnion_le_card_mul S (trouble P B) (trouble P B x).card
    (fun _ h => troubleConstant B (inside h))
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.biUnion (trouble P B)).card < (univ : Finset P).card by
      rw [card_univ]
      exact bound.trans_lt small)
  refine ⟨_,a.prop,?_⟩
  intro y hy inB
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact ha (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,inB⟩⟩)

variable [Fintype X]

theorem tally {Y : Type*} [Fintype Y] (f : Y → Prop) [DecidablePred f] :
    (univ.filter f).card = ∑ y, (if f y then 1 else 0 : ℕ) := by
  simp only [sum_boole,Nat.cast_id]

theorem troubleSum (P : Subgroup G) (B : Finset X) :
    ∑ x, (trouble P B x).card = Fintype.card P*B.card := by
  have eq (g : P) : (univ.filter fun x => g.val • x ∈ B) = move g.val⁻¹ B := by
    ext x
    rw [memMove,inv_inv]
    simp
  unfold trouble
  simp_rw [tally]
  rw [sum_comm]
  have h (g : P) : ∑ x : X, (if g.val • x ∈ B then 1 else 0 : ℕ) = B.card := by
    rw [← tally (fun x => g.val • x ∈ B),eq,moveCard]
  simp only [h,sum_const,card_univ,smul_eq_mul]

theorem findBase (P : Subgroup G) {C : Finset X} {k : ℕ}
    (room : C.card + k*B.card < Fintype.card X) :
    ∃ x ∉ C, k*(trouble P B x).card < Fintype.card P := by
  let U := univ \ C
  have q : k*B.card < U.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ C)
    rw [card_univ] at h
    unfold U
    omega
  by_contra! h
  have b := sum_le_sum (s:=U) (fun x hx => h x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul,← mul_sum] at b
  have le := b.trans (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => Nat.zero_le _)))
  rw [troubleSum,mul_comm (Fintype.card P),← mul_assoc] at le
  exact (Nat.mul_lt_mul_of_pos_right q (Fintype.card_pos (α:=P))).not_ge le

theorem cleanTile (p : Ab2 P) {C : Finset X} (room : C.card + 2^d*B.card < Fintype.card X)
    (big : ∀ x ∉ C, 2^d ≤ (patch P x).card) :
    ∃ x : X, ∃ S ∈ tiles P x d, S.card = 2^d ∧ ∀ y ∈ S, y ∉ B := by
  obtain ⟨x,hx,t⟩ := findBase P room
  obtain ⟨S,s,sz,_⟩ := fullTile p d (big x hx)
  obtain ⟨a,ha,free⟩ := translateAway (tilesInside s) (B:=B) (by rwa [sz])
  exact ⟨a • x,_,moveTiles (le_refl P) (p.cm a ha) s,(moveCard a S).trans sz,free⟩

end Ten.Three
end

/-!
## Many images at almost every point

We only need 2048 elements of a long line. Outside the union of
the pairwise coincidence sets, their images are already distinct.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Three

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    {P : Subgroup G} {D : G → Prop} {T : Finset G} {x : X} {a : G}

def collisions (X : Type*) [Fintype X] [MulAction G X] (T : Finset G) :=
  T.biUnion fun a => (T.erase a).biUnion fun b => fixedSet X (a⁻¹*b)

def Separated (D : G → Prop) (T : Finset G) :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → D (a⁻¹*b)

theorem collisionCount (low : Low D X) (h : Separated D T) (size : T.card = 2048) :
    ((collisions X T).card:ℝ) ≤ 1e-11*Fintype.card X := by
  let r := 1e-18*(Fintype.card X:ℝ)
  have c (a : G) (ha : a ∈ T) :
      (((T.erase a).biUnion fun b => fixedSet X (a⁻¹*b)).card:ℝ) ≤ T.card*r := by
    refine (unionBound (T.erase a) (fun b => fixedSet X (a⁻¹*b)) r ?_).trans ?_
    · intro b hb
      obtain ⟨ne,t⟩ := mem_erase.mp hb
      exact low _ (h _ ha _ t ne.symm)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
      (by unfold r;positivity)
  refine (unionBound T (fun a => (T.erase a).biUnion fun b => fixedSet X (a⁻¹*b))
    _ c).trans ?_
  rw [size]
  unfold r
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) (Fintype.card X)]

variable [Fintype G]

theorem collisionFree (sub : ∀ g ∈ T, g ∈ P) (off : x ∉ collisions X T) :
    T.card ≤ (patch P x).card := by
  have inj : Set.InjOn (fun g : G => g • x) (↑T : Set G) := by
    intro a ha b hb e
    by_contra ne
    have m : x ∈ fixedSet X (a⁻¹*b) := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change a • x = b • x at e
      rw [mul_smul,← e,inv_smul_smul]
    exact off (mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr
      ⟨b,mem_erase.mpr ⟨Ne.symm ne,hb⟩,m⟩⟩)
  exact card_le_card_of_injOn _ (fun g hg => memPatch.mpr ⟨g,sub g hg,rfl⟩) inj

theorem longTile (p : Ab2 P) (low : Low D X)
    (hn : 0 < Fintype.card X) (many : 10^6 < T.card)
    (sub : ∀ g ∈ T, g ∈ P) (sep : Separated D T)
    {B : Finset X} (small : (B.card:ℝ) ≤ 4e-12*Fintype.card X) :
    ∃ x : X, ∃ S ∈ tiles P x 11, S.card = 2048 ∧ ∀ y ∈ S, y ∉ B := by
  obtain ⟨U,inc,sz⟩ := exists_subset_card_eq (s:=T) (n:=2048) (by omega)
  have cut : Separated D U := fun _ h _ e => sep _ (inc h) _ (inc e)
  have room : (collisions X U).card + 2^11*B.card < Fintype.card X := by
    have z : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr hn
    have q : ((collisions X U).card:ℝ)+2^11*(B.card:ℝ) < Fintype.card X := by
      linarith only [collisionCount low cut sz,small,z]
    exact_mod_cast q
  refine cleanTile p room ?_
  intro x off
  rw [show (2:ℕ)^11 = 2048 by norm_num,← sz]
  exact collisionFree (fun _ h => sub _ (inc h)) off

end Ten.Three
end

#print axioms Ten.Three.fullTile
#print axioms Ten.Three.moveTiles
#print axioms Ten.Three.troubleSum
#print axioms Ten.Three.cleanTile
#print axioms Ten.Three.collisionCount
#print axioms Ten.Three.longTile
