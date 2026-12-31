import Merge.Local

/-!
# Reaching the desired number of blocks

A large component either has an inner ball of size at most b, or that
ball already contains b blocks. In the second case a refinement gives
enough small components to finish, or another large component in a smaller
outer region. We keep the two refinement depths separate.
-/
open Finset
open scoped Classical
namespace WeightedTree.Rules
variable {α P : Type*} {M h b D r K : ℕ} (A : Rules α P M h b D r K)

def Success (p : P) := ∃ Z : Finset α, b ≤ Z.card ∧ A.done p Z K

theorem ofSmall (p : P) (budget : A.level p ≤ D)
    (decay : ∀ Z : Finset α, Z.card < r^D)
    (T : Finset α) (wide : b ≤ T.card) (tiny : ∀ i ∈ T, (A.comp p i).card ≤ b) :
    A.Success p := by
  obtain ⟨I,sub,big,total⟩ := (A.part p).many T wide tiny
  have ne : I.Nonempty := by
    obtain ⟨z,hz⟩ := card_pos.mp (A.positive.trans_le big)
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp hz
    exact ⟨i,hi⟩
  refine ⟨_,big,A.raise _ _ _ _ A.room le_rfl ?_⟩
  refine A.assemble ne A.room (fun i _ => card_pos.mpr ⟨i,(A.part p).1 i⟩) total ?_
  intro i hi
  have bound : (A.localSet p i D).card ≤ (A.comp p i).card := card_le_card (A.sub p i _)
  have up := Nat.add_le_add_right (Nat.clog_mono_right 2 bound) D
  have room := A.fits (tiny _ (sub hi)) le_rfl
  exact A.raise p _ _ _ up room (A.oneComponent p i D le_rfl (by omega)
    (bound.trans (tiny _ (sub hi))) (Or.inr (decay _)))

def outer (p : P) (x : α) (d : ℕ) := A.ball p x ((d+1)*((D+1)*h))

theorem ofLarge (p : P) (x : α) (d : ℕ)
    (allSmall : ∀ Z : Finset α, Z.card < r^D)
    (budget : A.level p+d ≤ D) (wide : b ≤ (A.comp p x).card)
    (decay : (A.outer p x d).card ≤ M ∨ (A.outer p x d).card < r^d) :
    A.Success p := by
  induction d generalizing p x with
  | zero =>
    have eq : A.outer p x 0 = A.localSet p x D := by simp [outer,localSet]
    rw [eq,pow_zero] at decay
    have few : (A.localSet p x D).card ≤ M := by omega
    have own := A.leaf p _ few
    refine ⟨_,wide,A.fill p x K le_rfl ?_⟩
    apply A.raise p _ 0 K (Nat.zero_le _) le_rfl
    exact A.cut _ _ _ _ (show (A.ball p x h:Set α) ⊆ A.localSet p x D from A.localSub _ _ _) own
  | succ d ih =>
    let T := A.localSet p x D
    by_cases fit : T.card ≤ b
    · exact ⟨_,wide,A.raise p _ _ _ (A.fits fit le_rfl) le_rfl
        (A.oneComponent p x D le_rfl (by omega) fit (Or.inr (allSmall _)))⟩
    have many : b ≤ T.card := by omega
    let X := A.outer p x (d+1)
    by_cases close : X.card ≤ M
    · have sub : T ⊆ X := by
        apply A.mono
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      exact ⟨X,many.trans (card_le_card sub),
        A.raise p _ 0 K (Nat.zero_le _) le_rfl (A.leaf p X close)⟩
    obtain ⟨q,below,step,split⟩ := A.split p (by omega) X (Nat.lt_of_not_ge close)
    have back : A.Success q → A.Success p := by
      rintro ⟨Z,ok,done⟩
      exact ⟨Z,ok,A.back p q below _ _ done⟩
    apply back
    by_cases next : ∃ y ∈ T, b ≤ (A.comp q y).card
    · obtain ⟨y,hy,large⟩ := next
      have sub : A.outer q y d ⊆ X := by
        have a := A.nest p q below x y ((D+1)*h) ((d+1)*((D+1)*h)) hy
        unfold X outer
        rw [Nat.succ_mul (d+1),Nat.add_comm ((d+1)*((D+1)*h)) ((D+1)*h)]
        exact a
      have sub' := split y _ (Nat.mul_le_mul_right ((D+1)*h)
        (show d+1 ≤ D+1 by omega)) sub
      exact ih q y (by omega) large (descend (decay.resolve_left close) sub')
    · apply A.ofSmall q (by omega) allSmall T many
      intro y hy
      exact (lt_of_not_ge (fun bad => next ⟨y,hy,bad⟩)).le

theorem finish [Fintype α] (p : P) (start : A.level p = 0)
    (large : b ≤ Fintype.card α) (enough : Fintype.card α < r^D) : A.Success p := by
  have decay : ∀ Z : Finset α, Z.card < r^D := fun Z => (card_le_univ Z).trans_lt enough
  by_cases some : ∃ x, b ≤ (A.comp p x).card
  · obtain ⟨x,hx⟩ := some
    exact A.ofLarge p x D decay (by omega) hx (Or.inr (decay _))
  · apply A.ofSmall p (by omega) decay univ (by rwa [card_univ])
    exact fun x _ => (lt_of_not_ge (fun e => some ⟨x,e⟩)).le

#print axioms finish
end WeightedTree.Rules

