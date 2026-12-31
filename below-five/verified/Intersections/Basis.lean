import Intersections.Cells

/-!
# A pointwise base of logarithmic size

Pin x first. Each further pin doubles the set on which the
remaining stabilizer is forced to be the identity.
-/
open Finset Equiv Real Filter Ten.LocalBreak WeightedTree Copies
open scoped Classical
noncomputable section
namespace Intersections
variable {n k m : ℕ} {H K J : Subgroup (A n)} {x y z : Fin n} {a b g : A n}
    {X Y I T : Finset (Fin n)} {U : Set (A n)}

open ShortNormal
def Force (J : Subgroup (A n)) (P Q : Finset (Fin n)) :=
  ∀ g ∈ J, fixes g P → fixes g Q

theorem Force.restrict (h : Force J X Y) (sub : X ⊆ T) : Force J T Y :=
  fun _ hg f => h _ hg (fun _ m => f _ (sub m))

theorem Force.extend (c : Across H K) (u : Normal J H)
    (h : Force J X Y) (hx : x ∈ Y) (sub : Y ⊆ cell H K x)
    (ha : a ∈ H)  :
    Force J (insert (a.val x) X) (Y ∪ Y.image a.val) := by
  intro g hg pin z hz
  have f := h _ hg (fun _ m => pin _ (mem_insert_of_mem m))
  rcases mem_union.mp hz with l | r
  · exact f _ l
  obtain ⟨w,hw,rfl⟩ := mem_image.mp r
  have m : x ∈ Ten.LocalBreak.orbit K w := by
    rw [(parts K).2 _ _ (mem_inter.mp (sub hw)).2]
    exact (parts K).1 x
  exact transfer c u hg ha m (f _ hx) (f _ hw) (pin _ (mem_insert_self _ _))

theorem Force.disjoint (c : Across H K) (u : Normal J H)
    (h : Force J X Y) (hx : x ∈ Y) (sub : Y ⊆ cell H K x)
    (ha : a ∈ H) (hg : g ∈ J) (fx : fixes g X) (ne : g.val (a.val x) ≠ a.val x) :
    Disjoint Y (Y.image a.val) := by
  apply Finset.disjoint_left.mpr
  intro z hz ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  have f := h _ hg fx
  exact ne (transfer c u hg ha (mem_inter.mp (sub hw)).2 (f _ hw) (f _ hx) (f _ hz))

theorem double (c : Across H K) (u : Normal J H) (x : Fin n) (i : ℕ) :
    ∃ X Y : Finset (Fin n), X.card ≤ i+1 ∧ x ∈ Y ∧ Y ⊆ cell H K x ∧
      Force J X Y ∧ (Force J X (cell H K x) ∨ 2^i ≤ Y.card) := by
  induction i with
  | zero =>
    exact ⟨{x},{x},by simp,mem_singleton_self _,singleton_subset_iff.mpr
      ((partition_cell H K).1 _),fun _ _ f => f,Or.inr (by simp)⟩
  | succ i ih =>
    obtain ⟨X,Y,price,hx,sub,f,ok⟩ := ih
    by_cases done : Force J X (cell H K x)
    · exact ⟨X,Y,price.trans (Nat.le_succ _),hx,sub,f,Or.inl done⟩
    have size := ok.resolve_left done
    unfold Force fixes at done
    push Not at done
    obtain ⟨g,hg,fx,y,hy,ne⟩ := done
    obtain ⟨a,ha,rfl⟩ := (mem_orbit _ _ _).mp (mem_inter.mp hy).1
    have sep := Force.disjoint c u f hx sub ha hg fx ne
    refine ⟨insert (a.val x) X,Y ∪ Y.image a.val,
      (card_insert_le _ _).trans (Nat.succ_le_succ price),mem_union_left _ hx,
      union_subset sub ?_,Force.extend c u f hx sub ha,Or.inr ?_⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact send c ha hy (sub hw)
    rw [card_union_of_disjoint sep,card_image_of_injective _ a.val.injective,pow_succ]
    omega

theorem basis (c : Across H K) (u : Normal J H) (x : Fin n) (i e : ℕ)
    (high : n < 2^i) (cost : i+1 ≤ e) :
    ∃ P : Finset (Fin n), P.card ≤ e ∧ Force J P (cell H K x) := by
  obtain ⟨P,Y,h,_,_,_,ok⟩ := double c u x i
  exact ⟨P,h.trans cost,ok.resolve_right (fun s => high.not_ge
    (s.trans ((card_le_univ Y).trans_eq (Fintype.card_fin _))))⟩

#print axioms basis
end Intersections
end
