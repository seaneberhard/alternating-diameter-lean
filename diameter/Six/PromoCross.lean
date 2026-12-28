import Six.PromoDiagonal

/-! Forward exposure for the two cross losses, paper.tex 2005 and 3056.
Take each sample in X after shifting it back. The two independent training
lists are thus uniform on the same alphabet. Swapping their current entries
changes the sign of the cross-minus-diagonal loss, preserving all earlier losses.
-/

noncomputable section

namespace Six.PromoCross
open Finset Real PromoInsert PromoExposure PromoDiagonal

variable {m h : ℕ} {X α β : Type*}

abbrev TwoLists (m : ℕ) (X : Type*) := (Fin m → X) × (Fin m → X)

def swapAt (i : Fin m) : Equiv.Perm (TwoLists m X) :=
  let T : TwoLists m X → TwoLists m X := fun x =>
    (Function.update x.1 i (x.2 i), Function.update x.2 i (x.1 i))
  have hT : Function.Involutive T := by
    intro x
    simp [T]
  ⟨T, T, hT, hT⟩

def cross (z : Loss X) (i : Fin m) (x : TwoLists m X) : ℝ :=
  lastLoss z i (swapAt i x).1

def delta (z : Loss X) (i : Fin m) (x : TwoLists m X) : ℝ :=
  cross z i x - lastLoss z i x.1

theorem delta_swap (z : Loss X) (i : Fin m) (x : TwoLists m X) :
    delta z i (swapAt i x) = -delta z i x := by
  have he : swapAt i (swapAt i x) = x := (swapAt i).symm_apply_apply x
  unfold delta cross
  rw [he, neg_sub]

theorem delta_earlier (z : Loss X) {i j : Fin m} (hij : i < j) (x : TwoLists m X) :
    delta z i (swapAt j x) = delta z i x := by
  have he : (swapAt j x).1 ∘ incl i = x.1 ∘ incl i := by
    funext k
    have hk : incl i k ≠ j := by
      intro h; have hval : k.val = j.val := congrArg (@Fin.val m) h; omega
    exact Function.update_of_ne hk _ _
  have hf : (swapAt i (swapAt j x)).1 ∘ incl i = (swapAt i x).1 ∘ incl i := by
    funext k
    change Function.update (Function.update x.1 j (x.2 j)) i
      (Function.update x.2 j (x.1 j) i) (incl i k) = Function.update x.1 i (x.2 i) (incl i k)
    rw [Function.update_of_ne hij.ne]
    by_cases hki : incl i k = i
    · rw [hki, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hki, Function.update_of_ne hki]
      exact congrFun he k
  unfold delta cross lastLoss
  rw [he, hf]

theorem delta_orthogonal [Fintype X] (z : Loss X) {i j : Fin m} (hij : i < j) :
    ∑ x : TwoLists m X, delta z i x * delta z j x = 0 := by
  have hs := Equiv.sum_comp (swapAt j) (fun x : TwoLists m X => delta z i x * delta z j x)
  simp only [delta_earlier z hij, delta_swap, mul_neg, sum_neg_distrib] at hs
  linarith only [hs]

theorem delta_tail [Fintype X] (R : Finset (Fin m)) (z : Loss X) {M ε : ℝ}
    (hM : ∀ {k} (x : Fin k → X) j, 0 ≤ z x j ∧ z x j ≤ M)
    (hε : 0 ≤ ε) :
    (((univ : Finset (TwoLists m X)).filter fun x =>
        (∑ i ∈ R, lastLoss z i x.1) + ε ≤ ∑ i ∈ R, cross z i x).card : ℝ) * ε^2 ≤
      Fintype.card (TwoLists m X) * (R.card * M^2) := by
  apply count_deviations R (delta z) _ (fun _ _ _ _ hij => delta_orthogonal z hij) hε
  · intro x hx
    unfold delta
    rw [sum_sub_distrib]
    linarith only [(mem_filter.mp hx).2]
  · intro i _ x
    have h₁ : 0 ≤ lastLoss z i x.1 ∧ lastLoss z i x.1 ≤ M := hM _ _
    have h₂ : 0 ≤ cross z i x ∧ cross z i x ≤ M := hM _ _
    unfold delta
    exact sq_le_sq' (by linarith) (by linarith)


variable [Fintype X]

def failed (R : Finset (Fin m)) (z : Loss X) (K : ℝ) : Finset (TwoLists m X) :=
  univ.filter fun x => K ≤ ∑ i ∈ R, lastLoss z i x.1 ∨ K ≤ ∑ i ∈ R, cross z i x

/-- One test, evaluated on both the true and the other training list. -/
theorem count_failed (R : Finset (Fin m)) (z : Loss X) {M K ε : ℝ}
    (hM : ∀ {k} (x : Fin k → X) j, 0 ≤ z x j ∧ z x j ≤ M)
    (hε : 0 ≤ ε)
    (hD : (((univ : Finset (Fin m → X)).filter fun x =>
        K + ε ≤ ∑ i ∈ R, lastLoss z i x).card : ℝ) * ε^2 ≤
      Fintype.card (Fin m → X) * (R.card * M^2)) :
    ((failed R z (K+2*ε)).card : ℝ) * ε^2 ≤
      2 * Fintype.card (TwoLists m X) * (R.card * M^2) := by
  classical
  let A := (univ : Finset (Fin m → X)).filter fun x => K + ε ≤ ∑ i ∈ R, lastLoss z i x
  let C := (univ : Finset (TwoLists m X)).filter fun x =>
        (∑ i ∈ R, lastLoss z i x.1) + ε ≤ ∑ i ∈ R, cross z i x
  have sub : failed R z (K+2*ε) ⊆ A ×ˢ (univ : Finset (Fin m → X)) ∪ C := by
    intro x hx
    rw [mem_union, mem_product, mem_filter, mem_filter]
    simp only [mem_univ, true_and, and_true]
    rcases (mem_filter.mp hx).2 with hu | hu
    · exact Or.inl (by linarith only [hu, hε])
    · by_cases hh : K+ε ≤ ∑ i ∈ R, lastLoss z i x.1
      · exact Or.inl hh
      · exact Or.inr (by linarith only [hu, hh])
  have ub := (card_le_card sub).trans (card_union_le _ _)
  have ub' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ub) (sq_nonneg ε)
  rw [Nat.cast_add, card_product, Nat.cast_mul, card_univ] at ub'
  have hs : (C.card : ℝ) * ε^2 ≤
      Fintype.card (TwoLists m X) * (R.card * M^2) := delta_tail R z hM hε
  have ha := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin m → X)))
  change (A.card : ℝ) * ε^2 ≤ _ at hD
  simp only [TwoLists, Fintype.card_prod, Nat.cast_mul] at hs ⊢
  linarith only [ub', ha, hs]

variable [DecidableEq α] [Fintype α] [DecidableEq β] [Nonempty α]

/-- All four narrow losses, conditional on both words and both shifts. The maps
f and f' send the underlying uniform draw to the two shifted input alphabets.
In paper.tex 2003 take ε = 2 log(N) m^(2/3). -/
theorem four_losses [DecidableEq X] (f f' : X → α) (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (hB : ∀ g ∈ B, g.symm ∈ B) {g g' : Equiv.Perm β} (hg : g ∈ B) (hg' : g' ∈ B)
    {U N ε : ℝ} (hc : (Fintype.card α : ℝ) ≤ N) (hN : 1 < N) (hε : 0 ≤ ε)
    (hh : 0 < h) (hm : h ≤ m) (hU : 0 ≤ U)
    (himages : ∀ i ∈ rounds h m, ∀ y : Fin (i.val+1) → β,
      log (imagesIn e B y).card ≤ U) :
    let K := U * log ((m:ℝ)/h) - (rounds h m).card * log (1-1/N) + 2*ε
    let T := failed (rounds h m) (trainingLoss f e B g N) K
    let T' := failed (rounds h m) (trainingLoss f' e B g' N) K
    (((univ : Finset (TwoLists m X)).filter fun x => x ∈ T ∨ x.swap ∈ T').card : ℝ) * ε^2 ≤
      4 * Fintype.card (TwoLists m X) * ((rounds h m).card * (2 * log N)^2) := by
  classical
  intro K T T'
  have hL (l : X → α) (u : Equiv.Perm β) {k : ℕ} (x : Fin k → X) j :
      0 ≤ trainingLoss l e B u N x j ∧ trainingLoss l e B u N x j ≤ 2 * log N :=
    bounded_loss _ _ _ _ hN.le hc
  have hT : (T.card : ℝ) * ε^2 ≤
      2 * Fintype.card (TwoLists m X) * ((rounds h m).card * (2 * log N)^2) :=
    count_failed _ (trainingLoss f e B g N) (hL f g) hε
      (training_tail f e B hB hg hc hN hε hh hm hU himages)
  have hT' : (T'.card : ℝ) * ε^2 ≤
      2 * Fintype.card (TwoLists m X) * ((rounds h m).card * (2 * log N)^2) :=
    count_failed _ (trainingLoss f' e B g' N) (hL f' g') hε
      (training_tail f' e B hB hg' hc hN hε hh hm hU himages)
  let σ : Equiv.Perm (TwoLists m X) := Equiv.prodComm _ _
  have sub : ((univ : Finset (TwoLists m X)).filter fun x => x ∈ T ∨ x.swap ∈ T') ⊆
       T ∪ T'.map σ.toEmbedding := by
    intro x hx
    rcases (mem_filter.mp hx).2 with hx' | hx'
    · exact mem_union_left _ hx'
    · exact mem_union_right _ (mem_map.mpr ⟨x.swap, hx', rfl⟩)
  have ub := (card_le_card sub).trans (card_union_le _ _)
  rw [card_map] at ub
  have ub' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ub) (sq_nonneg ε)
  rw [Nat.cast_add] at ub'
  linarith only [ub', hT, hT']

end Six.PromoCross
