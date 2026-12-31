import Turn.Letter

/-!
# Bounding the number of conjugates of a nonidentity element
-/
open Subgroup MulAction Finset SparseAction CoprimeOrbit
open scoped Classical
noncomputable section
namespace Turn
variable {G : Type*} [Group G] {n k d m q : ℕ} [MulAction G (Fin n)]
    {J V W : Subgroup G} {a : G}

attribute [local instance] Turn.comm

def conjugates (J : Subgroup G) (a : G) := Set.range fun x : J => x.val*a*x.val⁻¹

theorem below [Finite G] (nor : J ≤ normalizer (V:Set G)) [IsMulCommutative V] (x : V) :
    Nat.card (conjugates J x.val) ≤ Nat.card (images (B:=↥V) (evaluation V) x) := by
  have reach (z : conjugates J x.val) :
      ∃ y : images (B:=↥V) (evaluation V) x, y.val.val = z.val := by
    obtain ⟨z,⟨g,rfl⟩⟩ := z
    let u : normalizer (V:Set G) := ⟨g.val,nor g.property⟩
    let a : acting V := V.normalizerMonoidHom.rangeRestrict u
    exact ⟨⟨evaluation V a x,⟨a,rfl⟩⟩,rfl⟩
  choose code hcode using reach
  apply Nat.card_le_card_of_injective code
  intro a b e
  exact Subtype.ext ((hcode a).symm.trans
    ((congrArg (fun y : images (B:=↥V) (evaluation V) x => y.val.val) e).trans (hcode b)))

theorem small_class [Finite G] (nor : J ≤ normalizer (V:Set G)) [IsMulCommutative V]
    (few : Few V n m) (ne : V ≠ ⊥) (low : m < n) (avoid : Avoid n k m) (hk : 0 < k)
    (small : Nat.card V ≤ 2^(n^2)) (q23 : q = 2 ∨ q = 3) (cp : Nat.Coprime q (Nat.card V))
    (limit : n^(6*k+4) < 2^d) :
    ∃ x ∈ V, x ≠ 1 ∧ Nat.card (conjugates J x) ≤ n^(3*d+1) := by
  have : Nontrivial V := (V.nontrivial_iff_ne_bot).mpr ne
  obtain ⟨x,hx,c⟩ := witness (letter_profile few) low (faithful V) avoid hk small q23 cp limit
  exact ⟨x.val,x.property,fun e => hx (Subtype.ext e),(below nor x).trans c⟩

#print axioms small_class
end Turn
end
