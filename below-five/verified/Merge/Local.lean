import Merge.Rules

/-!
# From a small ball to a full component

At each refinement, the child balls lie in disjoint child components.
Their cardinalities therefore sum to at most the parent's cardinality.
This is the input to the weighted binary tree.
-/

open Finset
open scoped Classical
namespace WeightedTree.Rules
variable {α P : Type*} {M h b D r K d : ℕ} (A : Rules α P M h b D r K)

def localSet (p : P) (x : α) (d : ℕ) := A.ball p x ((d+1)*h)

theorem localSub (p : P) (x : α) (d : ℕ) : A.ball p x h ⊆ A.localSet p x d :=
  A.mono p x _ _ (by rw [Nat.succ_mul];omega)

theorem localPos (p : P) (x : α) (d : ℕ) : 0 < (A.localSet p x d).card :=
  card_pos.mpr ⟨x,A.self _ _ _⟩

theorem leafDone (p : P) (x : α) (d : ℕ)
    (cost : Nat.clog 2 (A.localSet p x d).card+d ≤ K)
    (few : (A.localSet p x d).card ≤ M) :
    A.done p (A.comp p x) (Nat.clog 2 (A.localSet p x d).card+d) := by
  apply A.fill _ _ _ cost
  apply A.raise _ _ 0 _ (Nat.zero_le _) cost
  exact A.cut _ _ _ _ (show (A.ball p x h : Set α) ⊆ A.localSet p x d from A.localSub _ _ _)
    (A.leaf _ _ few)

theorem oneComponent (p : P) (x : α) (d : ℕ)
    (depth : d ≤ D) (allowed : A.level p + d ≤ 2*D)
    (small : (A.localSet p x d).card ≤ b)
    (decay : (A.localSet p x d).card ≤ M ∨ (A.localSet p x d).card < r^d) :
    A.done p (A.comp p x) (Nat.clog 2 (A.localSet p x d).card+d) := by
  induction d generalizing p x with
  | zero =>
    apply A.leafDone _ _ _ (A.fits small depth)
    rw [pow_zero] at decay
    omega
  | succ d ih =>
    have cost := A.fits small depth
    by_cases close : (A.localSet p x (d+1)).card ≤ M
    · exact A.leafDone _ _ _ cost close
    let X := A.localSet p x (d+1)
    let T := A.ball p x h
    have wide : M < X.card := Nat.lt_of_not_ge close
    obtain ⟨q,below,step,split⟩ := A.split p (by omega) X wide
    obtain ⟨I,sub,sep,cover⟩ := (A.part q).split T
    have ie : I.Nonempty := by
      have z : x ∈ T := A.self _ _ _
      obtain ⟨i,hi,_⟩ := mem_biUnion.mp (cover z)
      exact ⟨i,hi⟩
    have nest (i : α) (hi : i ∈ I) : A.localSet q i d ⊆ X := by
      have t := A.nest p q below x i h ((d+1)*h) (sub hi)
      unfold X localSet
      rw [Nat.succ_mul (d+1),Nat.add_comm ((d+1)*h) h]
      exact t
    let w := fun i => (A.localSet q i d).card
    have total : (∑ i ∈ I, w i) ≤ X.card :=
      charge (B:=fun i => A.localSet q i d) sep (fun i _ => A.sub q i _) nest
    have each (i : α) (hi : i ∈ I) : A.done q (A.comp q i) (Nat.clog 2 (w i)+d) := by
      have s := split i _ (WeightedTree.Rules.below (h:=h) depth) (nest i hi)
      exact ih q i (by omega) (by omega) ((card_le_card (nest i hi)).trans small)
        (descend (decay.resolve_left close) s)
    apply A.fill _ _ _ cost
    apply A.back p q below
    apply A.cut q _ (I.biUnion (A.comp q)) _ (show (T:Set α) ⊆ _ from cover)
    have ck : Nat.clog 2 X.card+d+1 ≤ K := by
      change Nat.clog 2 X.card+(d+1) ≤ K at cost
      omega
    exact A.assemble ie ck (fun i _ => A.localPos q i d) total each

#print axioms oneComponent
end WeightedTree.Rules

