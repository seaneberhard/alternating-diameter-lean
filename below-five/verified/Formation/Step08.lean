import Formation.Step07
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/PromoExposure.lean -/
/-!
Backwards exposure on uniform training lists, paper.tex 1995–2005 and 3056.
Swapping the last position with each occurrence of that prefix realises the
conditional average, including repeated letters.
-/
noncomputable section

namespace Six.PromoExposure
open Finset Real PromoInsert

variable {n : ℕ} {Ω X : Type*}

/-- The finite second-moment inequality used for both exposure orders. -/
theorem count_deviations [Fintype Ω] (R : Finset (Fin n)) (D : Fin n → Ω → ℝ)
    {M ε : ℝ} (hM : ∀ i ∈ R, ∀ x, (D i x)^2 ≤ M^2)
    (orth : ∀ i ∈ R, ∀ j ∈ R, i < j → ∑ x, D i x * D j x = 0)
    (hε : 0 ≤ ε) (S : Finset Ω) (hS : ∀ x ∈ S, ε ≤ ∑ i ∈ R, D i x) :
    (S.card : ℝ) * ε^2 ≤ Fintype.card Ω * (R.card * M^2) := by
  have diag (i) (hi : i ∈ R) :
      (∑ x, D i x * ∑ j ∈ R, D j x) = ∑ x, (D i x)^2 := by
    simp_rw [mul_sum]
    rw [sum_comm, sum_eq_single_of_mem i hi]
    · simp only [sq]
    · intro j hj hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · simpa only [mul_comm] using orth j hj i hi hlt
      · exact orth i hi j hj hgt
  calc
    _ = ∑ _x ∈ S, ε^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, (∑ i ∈ R, D i x)^2 :=
      sum_le_sum fun x hx => pow_le_pow_left₀ hε (hS x hx) _
    _ ≤ ∑ x, (∑ i ∈ R, D i x)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = ∑ i ∈ R, ∑ x, (D i x)^2 := by
      simp only [sq, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i hi => by simpa only [sq] using diag i hi
    _ ≤ ∑ _i ∈ R, ∑ _x : Ω, M^2 := by
      exact sum_le_sum fun i hi => sum_le_sum fun x _ => hM i hi x
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

abbrev Loss (X : Type*) := ∀ {k : ℕ}, (Fin k → X) → Fin k → ℝ

/-- Relabelling occurrences cannot change their loss. -/
def Symmetric (z : Loss X) : Prop :=
  ∀ {k : ℕ} (τ : Equiv.Perm (Fin k)) (x : Fin k → X) j, z (reorder τ x) j = z x (τ j)

def incl (i : Fin n) (j : Fin (i.val+1)) : Fin n :=
  ⟨j.val, lt_of_lt_of_le j.isLt i.isLt⟩

def lastLoss (z : Loss X) (i : Fin n) (x : Fin n → X) : ℝ :=
  z (x ∘ incl i) (Fin.last i.val)

def meanLoss (z : Loss X) (i : Fin n) (x : Fin n → X) : ℝ :=
  (∑ j, z (x ∘ incl i) j) / (i.val + 1 : ℕ)

def diff (z : Loss X) (i : Fin n) (x : Fin n → X) := lastLoss z i x - meanLoss z i x

lemma swap_restrict (i : Fin n) (u v : Fin (i.val+1)) (x : Fin n → X) :
    reorder (Equiv.swap (incl i u) (incl i v)) x ∘ incl i =
    reorder (Equiv.swap u v) (x ∘ incl i) := by
  have hinj : Function.Injective (incl i) := fun _ _ h => Fin.ext (congrArg (@Fin.val n) h)
  funext j
  exact congrArg x (hinj.swap_apply u v j)

variable {z : Loss X}

lemma diff_swap (hz : Symmetric z) (i : Fin n) (u v : Fin (i.val+1)) (x : Fin n → X) :
    diff z i (reorder (Equiv.swap (incl i u) (incl i v)) x) =
      z (x ∘ incl i) (Equiv.swap u v (Fin.last i.val)) - meanLoss z i x := by
  unfold diff lastLoss meanLoss
  rw [swap_restrict]
  simp only [hz _ _ _]
  rw [Equiv.sum_comp (Equiv.swap u v) (z (x ∘ incl i))]

lemma diff_later (hz : Symmetric z) {i j : Fin n} (hij : i < j)
    (k : Fin (i.val+1)) (x : Fin n → X) :
    diff z j (reorder (Equiv.swap i (incl i k)) x) = diff z j x := by
  let u : Fin (j.val+1) := ⟨i.val, by omega⟩
  let v : Fin (j.val+1) := ⟨k.val, by omega⟩
  have hu : Fin.last j.val ≠ u := by
    intro h; have he : j.val = i.val := congrArg (@Fin.val (j.val+1)) h; omega
  have hv : Fin.last j.val ≠ v := by
    intro h; have he : j.val = k.val := congrArg (@Fin.val (j.val+1)) h; omega
  change diff z j (reorder (Equiv.swap (incl j u) (incl j v)) x) = _
  rw [diff_swap hz, Equiv.swap_apply_of_ne_of_ne hu hv]
  rfl

lemma sum_diff_swaps (hz : Symmetric z) (i : Fin n) (x : Fin n → X) :
    ∑ k, diff z i (reorder (Equiv.swap i (incl i k)) x) = 0 := by
  have each (k : Fin (i.val+1)) : diff z i (reorder (Equiv.swap i (incl i k)) x) =
      z (x ∘ incl i) k - meanLoss z i x := by
    change diff z i (reorder (Equiv.swap (incl i (Fin.last i.val)) (incl i k)) x) = _
    rw [diff_swap hz, Equiv.swap_apply_left]
  have hp : (0 : ℝ) < ((i.val+1 : ℕ) : ℝ) := by positivity
  simp only [each, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    meanLoss, mul_div_cancel₀ _ hp.ne', sub_self]

/-- The loss of a later distinguished occurrence is unchanged under any
swap in a strictly earlier prefix. The earlier centred loss averages to zero. -/
theorem orthogonal [Fintype X] (hz : Symmetric z) {i j : Fin n} (hij : i < j) :
    ∑ x : Fin n → X, diff z i x * diff z j x = 0 := by
  let f (x : Fin n → X) := diff z i x * diff z j x
  have hzero : ∑ k, ∑ x : Fin n → X, f (reorder (Equiv.swap i (incl i k)) x) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    simp only [f, diff_later hz hij, ← sum_mul, sum_diff_swaps hz, zero_mul]
  simp only [Equiv.sum_comp _ f, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hzero
  have hp : (0 : ℝ) < ((i.val+1 : ℕ) : ℝ) := by positivity
  exact (mul_eq_zero.mp hzero).resolve_left hp.ne'

/-- The general backwards-exposure bound. R selects just the rounds after
the prescribed beginning. -/
theorem reverse_tail [Fintype X] (R : Finset (Fin n)) (hz : Symmetric z)
    {M ε : ℝ} (hM : ∀ {k} (x : Fin k → X) j, 0 ≤ z x j ∧ z x j ≤ M)
    (b : Fin n → ℝ) (hb : ∀ i ∈ R, ∀ x, meanLoss z i x ≤ b i) (hε : 0 ≤ ε) :
    (((univ : Finset (Fin n → X)).filter fun x =>
       (∑ i ∈ R, b i) + ε ≤ ∑ i ∈ R, lastLoss z i x).card : ℝ) * ε^2 ≤
      Fintype.card (Fin n → X) * (R.card * M^2) := by
  apply count_deviations R (diff z) _ (fun _ _ _ _ hij => orthogonal hz hij) hε
  · intro x hx
    have hl := (mem_filter.mp hx).2
    unfold diff
    rw [sum_sub_distrib]
    linarith only [hl, sum_le_sum (s := R) (fun i hi => hb i hi x)]
  · intro i _ x
    have hp : (0 : ℝ) < ((i.val+1 : ℕ) : ℝ) := by positivity
    have ha : 0 ≤ meanLoss z i x :=
      div_nonneg (sum_nonneg fun j _ => (hM _ j).1) hp.le
    have hc : meanLoss z i x ≤ M := by
      unfold meanLoss
      rw [div_le_iff₀ hp, mul_comm]
      calc
        _ ≤ ∑ _j : Fin (i.val+1), M := sum_le_sum fun j _ => (hM _ j).2
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL : 0 ≤ lastLoss z i x ∧ lastLoss z i x ≤ M := hM _ _
    unfold diff
    exact sq_le_sq' (by linarith) (by linarith)

end Six.PromoExposure
end
end

section
/- Six/PromoDiagonal.lean -/
/-! Training losses on actual permutation-ball predictions, paper.tex 1995–2005.
X is the training alphabet after any whole-cycle selection. Its map into the full
alphabet α lets the decoder work without knowledge of the selection. -/

noncomputable section

namespace Six.PromoDiagonal
open Finset Real PromoInsert PromoExposure

variable {m h : ℕ} {X α β : Type*}

/-- Zero-based positions of the training letters after the initial h pairs. -/
def rounds (h m : ℕ) := univ.filter (fun i : Fin m => h ≤ i.val)

theorem harmonic_tail (hh : 0 < h) (hm : h ≤ m) :
    (∑ i ∈ rounds h m, (1:ℝ) / (i.val + 1 : ℕ)) ≤ log ((m:ℝ) / h) := by
  have hi (k : ℕ) (hk : k ∈ Ico h m) :
      (1:ℝ) / (k + 1 : ℕ) ≤ log (k+1 : ℕ) - log k := by
    have hp : (0:ℝ) < k := Nat.cast_pos.mpr (hh.trans_le (mem_Ico.mp hk).1)
    have hp' : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
    have ht := log_le_sub_one_of_pos (div_pos hp hp')
    rw [log_div hp.ne' hp'.ne'] at ht
    have he : (k:ℝ) / (k + 1 : ℕ) - 1 = -(1 / (k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    linarith only [ht, he]
  calc
    _ = ∑ i ∈ Ico h m, (1:ℝ) / (i + 1 : ℕ) := by
      refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun i hi' => mem_Ico.mpr ⟨(mem_filter.mp hi').2, i.isLt⟩
      · exact fun _ _ _ _ => Fin.ext
      · intro j hj
        exact ⟨⟨j, (mem_Ico.mp hj).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hj).1⟩, rfl⟩
    _ ≤ ∑ i ∈ Ico h m, (log (i+1 : ℕ) - log i) := sum_le_sum hi
    _ = _ := by
      rw [sum_Ico_eq_sub _ hm, sum_range_sub (fun i : ℕ => log i),
        sum_range_sub (fun i : ℕ => log i), log_div
          (Nat.cast_pos.mpr (hh.trans_le hm)).ne' (Nat.cast_pos.mpr hh).ne']
      ring

variable [DecidableEq α] [Fintype α] [DecidableEq β]

def trainingLoss (f : X → α) (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (g : Equiv.Perm β) (N : ℝ) : Loss X :=
  fun {_} x j => -log (predict (candidates (restrictions e B) ((g ∘ e) ∘ (f ∘ x)))
    (f ∘ x) (1/N) j (f (x j)))

theorem training_symmetric (f : X → α) (e : α ↪ β) (B : Finset (Equiv.Perm β))
    (g : Equiv.Perm β) (N : ℝ) : Symmetric (trainingLoss f e B g N) := by
  intro k τ x j
  have heq : (g ∘ e) ∘ (f ∘ reorder τ x) = reorder τ ((g ∘ e) ∘ (f ∘ x)) := rfl
  dsimp only [trainingLoss]
  rw [heq, candidates_reorder, show f ∘ reorder τ x = reorder τ (f ∘ x) by rfl, predict_reorder]
  rfl

/-- Finite version of the diagonal estimate with a free deviation ε. -/
theorem training_tail [Fintype X] [Nonempty α] (f : X → α) (e : α ↪ β)
    (B : Finset (Equiv.Perm β)) (hB : ∀ g ∈ B, g.symm ∈ B)
    {g : Equiv.Perm β} (hg : g ∈ B) {U N ε : ℝ}
    (hc : (Fintype.card α : ℝ) ≤ N) (hN : 1 < N) (hε : 0 ≤ ε)
    (hh : 0 < h) (hm : h ≤ m) (hU : 0 ≤ U)
    (himages : ∀ i ∈ rounds h m, ∀ y : Fin (i.val+1) → β,
      log (imagesIn e B y).card ≤ U) :
    (((univ : Finset (Fin m → X)).filter fun x =>
      U * log ((m:ℝ)/h) - (rounds h m).card * log (1-1/N) + ε ≤
      ∑ i ∈ rounds h m, lastLoss (trainingLoss f e B g N) i x).card : ℝ) * ε^2 ≤
      Fintype.card (Fin m → X) * ((rounds h m).card * (2 * log N)^2) := by
  let z : Loss X := trainingLoss f e B g N
  let b (i : Fin m) := U / (i.val+1 : ℕ) - log (1-1/N)
  have hNp : 0 < N := zero_lt_one.trans hN
  have hmem : g ∘ e ∈ restrictions e B := mem_image.mpr ⟨g, hg, rfl⟩
  have hb (i) (hi : i ∈ rounds h m) (x : Fin m → X) : meanLoss z i x ≤ b i := by
    let a := f ∘ (x ∘ incl i)
    have hl : log (candidates (restrictions e B) ((g ∘ e) ∘ a)).card ≤ U := by
      rw [candidates_card e B hB]
      exact himages i hi _
    exact insert_loss (Nat.succ_pos _) (mem_candidates hmem a)
      (by positivity) ((div_lt_iff₀ hNp).mpr (by simpa)) hl
  have hz : ∀ {k} (x : Fin k → X) j, 0 ≤ z x j ∧ z x j ≤ 2 * log N :=
    fun {_} _ _ => bounded_loss _ _ _ _ hN.le hc
  have hsum : (∑ i ∈ rounds h m, b i) ≤
      U * log ((m:ℝ)/h) - (rounds h m).card * log (1-1/N) := by
    dsimp only [b]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    refine sub_le_sub ?_ le_rfl
    have hh' := mul_le_mul_of_nonneg_left (harmonic_tail hh hm) hU
    rw [mul_sum] at hh'
    simpa only [← mul_div_assoc, mul_one] using hh'
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
    (sq_nonneg ε)) (reverse_tail _ (training_symmetric f e B g N) hz b hb hε)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (add_le_add_left hsum ε).trans (mem_filter.mp hx).2⟩

end Six.PromoDiagonal
end
end

section
/- Six/PromoCross.lean -/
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
end
end

section
/- Six/PromoMeans.lean -/
/-!
# Averaging the wide predictors

The extra factor in the tail of a narrow training record, paper.tex lines
3044–3056. Uniform averaging over subsets keeps the loss on a true training
pair at most the selected fraction of the full wide loss.
-/

namespace Six.PromoMeans

noncomputable section

open Finset

variable {t a : ℕ}

/-- The family of all choices of exactly `a` of the `t` wide tests. -/
def choices (t a : ℕ) := (univ : Finset (Fin t)).powersetCard a

theorem card_choices (t a : ℕ) : (choices t a).card = t.choose a := by
  rw [choices, card_powersetCard, card_univ, Fintype.card_fin]

/-- The extra factor of the decoder weight in lines 3044–3048. -/
def factor (a : ℕ) (p : Fin t → ℝ) : ℝ :=
  (t.choose a : ℝ)⁻¹ * ∑ I ∈ choices t a, ∏ i ∈ I, p i

@[simp] theorem factor_zero (p : Fin t → ℝ) : factor 0 p = 1 := by
  simp [factor, choices]

theorem factor_pos (ha : a ≤ t) (p : Fin t → ℝ) (hp : ∀ i, 0 < p i) :
    0 < factor a p := by
  have hc : 0 < (t.choose a : ℝ) := by exact_mod_cast Nat.choose_pos ha
  apply mul_pos (inv_pos.mpr hc)
  apply sum_pos (fun I _ => prod_pos fun i _ => hp i)
  exact card_pos.mp ((card_choices t a).symm ▸ Nat.choose_pos ha)

theorem factor_le_one (ha : a ≤ t) (p : Fin t → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 1) : factor a p ≤ 1 := by
  have hc : 0 < (t.choose a : ℝ) := by exact_mod_cast Nat.choose_pos ha
  calc
    factor a p ≤ (t.choose a : ℝ)⁻¹ * ∑ _I ∈ choices t a, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      exact sum_le_sum fun I _ => prod_le_one₀ (fun i _ => hp i) (fun i _ => hp' i)
    _ = 1 := by rw [sum_const, nsmul_eq_mul, mul_one, card_choices, inv_mul_cancel₀ hc.ne']

/-- Fixing a test and removing it leaves an arbitrary subset of one smaller size. -/
theorem card_containing (i : Fin (t + 1)) :
    ((choices (t + 1) (a + 1)).filter fun I => i ∈ I).card = t.choose a := by
  simpa [choices, singleton_subset_iff] using
    card_filter_powersetCard_subset ({i} : Finset (Fin (t + 1))) univ (a + 1)
      (subset_univ _) (by simp)

/-- Exact double count, including the case of no tests. -/
theorem average_subset_sum (ha : a ≤ t) (v : Fin t → ℝ) :
    (t.choose a : ℝ)⁻¹ * (∑ I ∈ choices t a, ∑ i ∈ I, v i) =
      (a : ℝ) / t * ∑ i, v i := by
  cases a with
  | zero => simp [choices]
  | succ a =>
    cases t with
    | zero => omega
    | succ t =>
      have hsub (I : Finset (Fin (t + 1))) :
          (∑ i ∈ I, v i) = ∑ i, if i ∈ I then v i else 0 := by
        rw [← sum_filter]
        simp
      have hsum : (∑ I ∈ choices (t + 1) (a + 1), ∑ i ∈ I, v i) =
          (t.choose a : ℝ) * ∑ i, v i := by
        rw [sum_congr rfl (fun I _ => hsub I)]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, card_containing]
      have hc : 0 < ((t + 1).choose (a + 1) : ℝ) := by exact_mod_cast Nat.choose_pos ha
      have ht : 0 < ((t + 1 : ℕ) : ℝ) := by positivity
      have hmul : ((t + 1 : ℕ) : ℝ) * (t.choose a : ℝ) =
          ((t + 1).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq t a
      rw [hsum, ← mul_assoc]
      congr 1
      field_simp
      rw [mul_comm, hmul]

/-- Jensen's inequality for the log, followed by the exact incidence count.
No restriction on `p i` beyond positivity is needed. -/
theorem neg_log_factor_le (ha : a ≤ t) (p : Fin t → ℝ) (hp : ∀ i, 0 < p i) :
    -Real.log (factor a p) ≤ (a : ℝ) / t * (-Real.log (∏ i, p i)) := by
  have hc : 0 < (t.choose a : ℝ) := by exact_mod_cast Nat.choose_pos ha
  have hw : (∑ _I ∈ choices t a, (t.choose a : ℝ)⁻¹) = 1 := by
    rw [sum_const, nsmul_eq_mul, card_choices, mul_inv_cancel₀ hc.ne']
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := choices t a) (w := fun _ => (t.choose a : ℝ)⁻¹)
    (p := fun I => ∏ i ∈ I, p i) (fun _ _ => (inv_pos.mpr hc).le) hw
    (fun _ _ => prod_pos fun i _ => hp i)
  have hlog (I : Finset (Fin t)) :
      Real.log (∏ i ∈ I, p i) = ∑ i ∈ I, Real.log (p i) :=
    Real.log_prod fun i _ => (hp i).ne'
  rw [mul_neg, neg_le_neg_iff, hlog univ, ← average_subset_sum ha (fun i => Real.log (p i))]
  simpa only [smul_eq_mul, ← mul_sum, hlog, factor] using hj

/-- On the selected letters the mean extra cost is at most `a * b`, with
`b = β L`. The sum form also applies to an empty set. -/
theorem sum_neg_log_factor_le {X : Type*} (H : Finset X) (ha : a ≤ t)
    (p : X → Fin t → ℝ) (hp : ∀ x ∈ H, ∀ i, 0 < p x i) (b : ℝ)
    (hH : (∑ x ∈ H, -Real.log (∏ i, p x i)) ≤ H.card * ((t : ℝ) * b)) :
    (∑ x ∈ H, -Real.log (factor a (p x))) ≤ H.card * ((a : ℝ) * b) := by
  by_cases ht : t = 0
  · have ha0 : a = 0 := Nat.eq_zero_of_le_zero (ht ▸ ha)
    simp [ha0]
  calc
    _ ≤ ∑ x ∈ H, ((a : ℝ) / t * (-Real.log (∏ i, p x i))) :=
      sum_le_sum fun x hx => neg_log_factor_le ha (p x) (hp x hx)
    _ ≤ (a : ℝ) / t * (H.card * ((t : ℝ) * b)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by
      have hne : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      field_simp

/-- Smoothing bounds each individual log loss by `B = 2 L`. Only the
`a` tests in a subset have to be charged. -/
theorem neg_log_factor_bounds (ha : a ≤ t) (p : Fin t → ℝ) (hp : ∀ i, 0 < p i)
    (hp' : ∀ i, p i ≤ 1) (B : ℝ) (hB : ∀ i, -Real.log (p i) ≤ B) :
    0 ≤ -Real.log (factor a p) ∧ -Real.log (factor a p) ≤ a * B := by
  refine ⟨neg_nonneg.mpr <| Real.log_nonpos (factor_pos ha p hp).le
    (factor_le_one ha p (fun i => (hp i).le) hp'), ?_⟩
  have htot : -Real.log (∏ i, p i) ≤ t * B := by
    rw [Real.log_prod (fun i _ => (hp i).ne'), ← sum_neg_distrib]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => hB i)
  by_cases ht : t = 0
  · have ha0 : a = 0 := Nat.eq_zero_of_le_zero (ht ▸ ha)
    simp [ha0]
  refine (neg_log_factor_le ha p hp).trans ?_
  refine (mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ (a : ℝ) / t)).trans_eq ?_
  have hne : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  field_simp

/-! ### Uniform samples from H (paper.tex line 3056) -/

variable {X J : Type*} [Fintype J] [DecidableEq J]

/-- All independent training lists with entries in the selected set. For the
two narrow tests we may take `J = Fin 2 × Fin (ℓ - h₀)`. -/
def samples (H : Finset X) (J : Type*) [Fintype J] [DecidableEq J] : Finset (J → X) :=
  Fintype.piFinset fun _ : J => H

theorem sum_cross_zero (H : Finset X) (v : X → ℝ) (hv : ∑ x ∈ H, v x = 0)
    (i j : J) (hij : i ≠ j) :
    ∑ r ∈ samples H J, v (r i) * v (r j) = 0 := by
  let w (k : J) (x : X) := (if k = i then v x else 1) * (if k = j then v x else 1)
  have hw (r : J → X) : v (r i) * v (r j) = ∏ k, w k (r k) := by
    simp only [w, prod_mul_distrib]
    rw [Fintype.prod_ite_eq' i (fun k => v (r k)), Fintype.prod_ite_eq' j (fun k => v (r k))]
  rw [sum_congr rfl (fun r _ => hw r), samples, sum_prod_piFinset H w]
  exact prod_eq_zero (mem_univ i) (by simp [w, hij, hv])

/-- A direct finite second moment estimate. The off-diagonal terms cancel
by summing one of the two independent coordinates. -/
theorem sum_sq_le (H : Finset X) (J : Type*) [Fintype J] [DecidableEq J]
    (v : X → ℝ) (hv : ∑ x ∈ H, v x = 0) (M : ℝ) (hM : ∀ x ∈ H, v x ^ 2 ≤ M ^ 2) :
    (∑ r ∈ samples H J, (∑ i, v (r i)) ^ 2) ≤
      (samples H J).card * ((Fintype.card J : ℝ) * M ^ 2) := by
  let S := samples H J
  have hdiag (i : J) :
      (∑ r ∈ S, v (r i) * ∑ j, v (r j)) = ∑ r ∈ S, v (r i) ^ 2 := by
    simp_rw [mul_sum]
    rw [sum_comm, sum_eq_single i]
    · simp only [sq]
    · exact fun j _ hji => sum_cross_zero H v hv i j (Ne.symm hji)
    · simp
  calc
    _ = ∑ i : J, ∑ r ∈ S, v (r i) ^ 2 := by
      simp only [sq, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by simpa only [sq] using hdiag i
    _ ≤ ∑ _i : J, ∑ _r ∈ S, M ^ 2 := by
      exact sum_le_sum fun i _ => sum_le_sum fun r hr => hM _ (Fintype.mem_piFinset.mp hr i)
    _ = _ := by
      simp only [S, sum_const, card_univ, nsmul_eq_mul]
      ring

/-- Chebyshev's bound for a sum of independent uniformly sampled charges.
The event count is left unnormalised to make all cardinalities explicit. -/
theorem count_upper_tail (H : Finset X) (hH : H.Nonempty)
    (J : Type*) [Fintype J] [DecidableEq J] (f : X → ℝ) (M b ε : ℝ)
    (hf : ∀ x ∈ H, 0 ≤ f x ∧ f x ≤ M)
    (hb : (∑ x ∈ H, f x) ≤ H.card * b) (hε : 0 ≤ ε) :
    (((samples H J).filter fun r => Fintype.card J * b + ε ≤ ∑ i, f (r i)).card : ℝ) * ε ^ 2 ≤
      (samples H J).card * ((Fintype.card J : ℝ) * M ^ 2) := by
  let μ := (∑ x ∈ H, f x) / H.card
  have hcard : (0 : ℝ) < H.card := by exact_mod_cast card_pos.mpr hH
  have hμ : 0 ≤ μ := div_nonneg (sum_nonneg fun x hx => (hf x hx).1) hcard.le
  have hμb : μ ≤ b := (div_le_iff₀ hcard).mpr (by rw [mul_comm]; exact hb)
  have hμM : μ ≤ M := by
    apply (div_le_iff₀ hcard).mpr
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => (hf x hx).2
  let v (x : X) := f x - μ
  have hv : ∑ x ∈ H, v x = 0 := by
    simp only [v, sum_sub_distrib, sum_const, nsmul_eq_mul, μ]
    rw [mul_div_cancel₀ _ hcard.ne', sub_self]
  have hM (x : X) (hx : x ∈ H) : v x ^ 2 ≤ M ^ 2 := by
    obtain ⟨h₁,h₂⟩ := hf x hx
    apply sq_le_sq' <;> dsimp [v] <;> linarith
  let bad := (samples H J).filter fun r => Fintype.card J * b + ε ≤ ∑ i, f (r i)
  calc
    _ = ∑ _r ∈ bad, ε ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ bad, (∑ i, v (r i)) ^ 2 := by
      apply sum_le_sum
      intro r hr
      have hr' := (mem_filter.mp hr).2
      have hlow : ε ≤ ∑ i, v (r i) := by
        simp only [v, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
        have he := mul_le_mul_of_nonneg_left hμb (Nat.cast_nonneg (Fintype.card J))
        linarith
      exact pow_le_pow_left₀ hε hlow _
    _ ≤ ∑ r ∈ samples H J, (∑ i, v (r i)) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := sum_sq_le H J v hv M hM

/-- Explicit exceptional count for the extra wide charges on all narrow
training letters. This is the variance step in line 3056 with `B = 2 L` and
`b = β L`, conditional on the selected set and the shifts. -/
theorem count_factor_tail (H : Finset X) (hH : H.Nonempty)
    (J : Type*) [Fintype J] [DecidableEq J] (ha : a ≤ t)
    (p : X → Fin t → ℝ) (hp : ∀ x ∈ H, ∀ i, 0 < p x i) (hp' : ∀ x ∈ H, ∀ i, p x i ≤ 1)
    (B b ε : ℝ) (hB : ∀ x ∈ H, ∀ i, -Real.log (p x i) ≤ B)
    (hb : (∑ x ∈ H, -Real.log (∏ i, p x i)) ≤ H.card * ((t : ℝ) * b)) (hε : 0 ≤ ε) :
    (((samples H J).filter fun r => Fintype.card J * ((a : ℝ) * b) + ε ≤
      ∑ j, -Real.log (factor a (p (r j)))).card : ℝ) * ε ^ 2 ≤
      (samples H J).card * ((Fintype.card J : ℝ) * ((a : ℝ) * B) ^ 2) :=
  count_upper_tail H hH J (fun x => -Real.log (factor a (p x))) (a * B) (a * b) ε
    (fun x hx => neg_log_factor_bounds ha (p x) (hp x hx) (hp' x hx) B (hB x hx))
    (sum_neg_log_factor_le H ha p hp b hb) hε

/-- The number of labelled draws depends on the selected set only through
its cardinality. This permits the common rank space of line 3076. -/
theorem card_samples (H : Finset X) (J : Type*) [Fintype J] [DecidableEq J] :
    (samples H J).card = H.card ^ Fintype.card J := by
  simp [samples, Fintype.card_piFinset]

/-- Coordinatewise shifts preserving H do not change the number of samples
satisfying any event. Hence the shifted-back lists still have the independent
uniform law, conditional on H and the shifts (line 3056). -/
theorem count_shifted_samples (H : Finset X) (e : J → Equiv.Perm X)
    (he : ∀ j, ∀ x ∈ H, e j x ∈ H) (P : (J → X) → Prop) [DecidablePred P] :
    ((samples H J).filter fun r => P (fun j => e j (r j))).card =
      ((samples H J).filter P).card := by
  classical
  let E (r : J → X) (j : J) := e j (r j)
  have hinj : Function.Injective E := by
    intro r s hrs
    exact funext fun j => (e j).injective (congrFun hrs j)
  have hperm : (samples H J).image E = samples H J := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      exact fun r hr => Fintype.mem_piFinset.mpr fun j => he j _ (Fintype.mem_piFinset.mp hr j)
    · rw [card_image_of_injective _ hinj]
  have h := congrArg Finset.card (filter_image (s := samples H J) (f := E) (p := P))
  rw [hperm, card_image_of_injective _ hinj] at h
  exact h.symm

/-- Exceptional count for the original draws when the charges are measured
after shifting each training letter back. -/
theorem count_shifted_factor_tail (H : Finset X) (hH : H.Nonempty)
    (e : J → Equiv.Perm X) (he : ∀ j, ∀ x ∈ H, e j x ∈ H) (ha : a ≤ t)
    (p : X → Fin t → ℝ) (hp : ∀ x ∈ H, ∀ i, 0 < p x i) (hp' : ∀ x ∈ H, ∀ i, p x i ≤ 1)
    (B b ε : ℝ) (hB : ∀ x ∈ H, ∀ i, -Real.log (p x i) ≤ B)
    (hb : (∑ x ∈ H, -Real.log (∏ i, p x i)) ≤ H.card * ((t : ℝ) * b)) (hε : 0 ≤ ε) :
    (((samples H J).filter fun r => Fintype.card J * ((a : ℝ) * b) + ε ≤
      ∑ j, -Real.log (factor a (p (e j (r j))))).card : ℝ) * ε ^ 2 ≤
      (H.card ^ Fintype.card J : ℕ) * ((Fintype.card J : ℝ) * ((a : ℝ) * B) ^ 2) := by
  rw [count_shifted_samples H e he (fun r => Fintype.card J * ((a : ℝ) * b) + ε ≤
    ∑ j, -Real.log (factor a (p (r j)))), ← card_samples]
  exact count_factor_tail H hH J ha p hp hp' B b ε hB hb hε

end

end Six.PromoMeans
end

section
/- Six/PromoRecords.lean -/
/-!
Counting paired training records, paper.tex 1974–2011, 3042–3058.
The letters of A are proposed pairs (x,y). A round records two such letters *before*
updating the history. Neither the sampling law nor independence of successive rounds
is required for the counting argument.
-/
noncomputable section

namespace Six.PromoRecords

open Finset Real

variable {H A : Type*}

/-- Total of a quantity charged at each successive history. -/
def along (next : H → A → H) (charge : H → A → ℝ) :
    {m : ℕ} → H → (Fin m → A) → ℝ
  | 0, _, _ => 0
  | m+1, h, r => charge h (r 0) + along next charge (m := m) (next h (r 0)) (Fin.tail r)

variable [Fintype A]

/-- The Kraft bound for an adaptive prediction rule. -/
theorem sum_exp_neg_along (next : H → A → H) (charge : H → A → ℝ)
    (hcharge : ∀ h, ∑ a, exp (-charge h a) ≤ 1) (m : ℕ) (h : H) :
    ∑ r : Fin m → A, exp (-along next charge h r) ≤ 1 := by
  induction m generalizing h with
  | zero => simp [along]
  | succ m ih =>
    let e : A × (Fin m → A) ≃ (Fin (m+1) → A) := Fin.consEquiv (fun _ => A)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine le_trans (sum_le_sum ?_) (hcharge h)
    intro a _
    simp only [e, Fin.consEquiv_apply, along, Fin.cons_zero, Fin.tail_cons, neg_add, exp_add]
    rw [← mul_sum]
    exact mul_le_of_le_one_right (exp_pos _).le (ih (next h a))

/-- A set of retained continuations each having bounded cumulative cost. -/
theorem card_continuations (next : H → A → H) (charge : H → A → ℝ)
    (hcharge : ∀ h, ∑ a, exp (-charge h a) ≤ 1)
    {m : ℕ} (h : H) (S : Finset (Fin m → A)) {B : ℝ}
    (hS : ∀ r ∈ S, along next charge h r ≤ B) :
    (S.card : ℝ) ≤ exp B := by
  have hsum : (S.card : ℝ) * exp (-B) ≤ 1 := by
    calc
      _ = ∑ _r ∈ S, exp (-B) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ S, exp (-along next charge h r) :=
        sum_le_sum fun r hr => exp_le_exp.mpr (neg_le_neg (hS r hr))
      _ ≤ ∑ r : Fin m → A, exp (-along next charge h r) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (exp_pos _).le
      _ ≤ 1 := sum_exp_neg_along next charge hcharge m h
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at hsum
  exact hsum

/-- Sum of the unnormalised weights on a proposed pair at the current history. -/
def normalizer (w : H → A → ℝ) (h : H) : ℝ := ∑ a, w h a

/-- The two letters use the same normaliser. We majorise log N by its tangent
at exp b, so that the retained-record criterion uses the arithmetic sum of N. -/
def pairedCharge (w price : H → A → ℝ) (b : ℝ) (h : H) (p : A × A) : ℝ :=
  2 * (normalizer w h / exp b - 1 + b) + (price h p.1 + price h p.2)

theorem pairedCharge_bound [Nonempty A] (w price : H → A → ℝ)
    (hw : ∀ h a, exp (-price h a) ≤ w h a) (b : ℝ) (h : H) :
    ∑ p : A × A, exp (-pairedCharge w price b h p) ≤ 1 := by
  have hN : 0 < normalizer w h :=
    sum_pos (fun a _ => (exp_pos _).trans_le (hw h a)) univ_nonempty
  let c := normalizer w h / exp b - 1 + b
  have hc : log (normalizer w h) ≤ c := by
    have ht := log_le_sub_one_of_pos (div_pos hN (exp_pos b))
    rw [log_div hN.ne' (exp_pos b).ne', log_exp] at ht
    dsimp [c]
    linarith
  let f : A → ℝ := fun a => exp (-price h a) / exp c
  have hf : ∑ a, f a ≤ 1 := by
    dsimp [f]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ (exp_pos c), one_mul]
    exact (sum_le_sum fun a _ => hw h a).trans ((log_le_iff_le_exp hN).mp hc)
  calc
    _ = ∑ a, ∑ a', f a * f a' := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
      change exp (-(2 * c + (price h a + price h a'))) = _
      rw [show -(2 * c + (price h a + price h a')) =
        (-price h a - c) + (-price h a' - c) by ring, exp_add, exp_sub, exp_sub]
    _ = (∑ a, f a) * ∑ a, f a := by simp only [← mul_sum, ← sum_mul]
    _ ≤ 1 := (mul_le_of_le_one_right
      (sum_nonneg fun a _ => (div_pos (exp_pos _) (exp_pos c)).le) hf).trans hf

theorem along_pairedCharge (next : H → A × A → H) (w price : H → A → ℝ)
    (b : ℝ) {m : ℕ} (h : H) (r : Fin m → A × A) :
    along next (pairedCharge w price b) h r =
      2 * (along next (fun s _ => normalizer w s) h r / exp b - m + m * b) +
        along next (fun s p => price s p.1 + price s p.2) h r := by
  induction m generalizing h with
  | zero => simp [along]
  | succ m ih =>
    simp only [along, pairedCharge, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Finite version of the continuation count. The first criterion corresponds to the
sum used in the Markov step and the second to the losses on the two true letters.
The bound also holds for an empty continuation or an empty set of retained records. -/
theorem paired_count [Nonempty A] (next : H → A × A → H) (w price : H → A → ℝ)
    (hw : ∀ h a, exp (-price h a) ≤ w h a)
    {m : ℕ} (h : H) (S : Finset (Fin m → A × A)) {b L : ℝ}
    (hN : ∀ r ∈ S, along next (fun s _ => normalizer w s) h r ≤ m * exp b)
    (hL : ∀ r ∈ S, along next (fun s p => price s p.1 + price s p.2) h r ≤ L) :
    (S.card : ℝ) ≤ exp (2 * m * b + L) := by
  apply card_continuations next (pairedCharge w price b) (pairedCharge_bound w price hw b) h S
  intro r hr
  rw [along_pairedCharge]
  have hnorm := (div_le_iff₀ (exp_pos b)).mpr (hN r hr)
  linarith only [hnorm, hL r hr]

end Six.PromoRecords
end
end

section
/- Six/PromoCycles.lean -/
/-!
Whole-cycle choice in the wide tests, paper.tex lines 3019–3028 and 3076.
Loss bounds are stated as sums, so that no cardinality is divided out in a
conditioning argument. The score threshold B is t β L.
-/

namespace Six.PromoCycles

open Finset Function

variable {α : Type*}

/-- Finite Markov estimate with the fraction of small observations made explicit. -/
lemma many_small (S : Finset α) (z : α → ℝ) (hz : ∀ x ∈ S, 0 ≤ z x)
    {b r : ℝ} (hb : 0 < b)
    (h : ∑ x ∈ S, z x ≤ (1 - r) * b * S.card) :
    r * S.card ≤ ((S.filter fun x => z x ≤ b).card : ℝ) := by
  have ht : (S.card : ℝ) * b ≤ (∑ x ∈ S, z x) +
      ((S.filter fun x => z x ≤ b).card : ℝ) * b := by
    calc
      _ = ∑ _x ∈ S, b := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, (z x + if z x ≤ b then b else 0) := by
        apply sum_le_sum
        intro x hx
        split
        · exact le_add_of_nonneg_left (hz x hx)
        · simpa using (not_le.mp ‹¬ z x ≤ b›).le
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ hb
  linarith only [h, ht]

/-- Probability of retaining the wide draw for a finite uniform experiment.
Here z is the mean loss of the draw on the whole colour class. -/
theorem many_wide_draws (S : Finset α) (z : α → ℝ) (hz : ∀ x ∈ S, 0 ≤ z x)
    {B : ℝ} (hB : 0 < B) (h : ∑ x ∈ S, z x ≤ 0.99991 * B * S.card) :
    0.00002 * S.card ≤ ((S.filter fun x => z x ≤ 0.99993 * B).card : ℝ) := by
  apply many_small S z hz (by positivity)
  linarith only [h, show 0 ≤ B * S.card by positivity]

variable [DecidableEq α] {d D : ℕ} {C G : Finset (Finset α)} {B : ℝ}

lemma union_card (dis : (C : Set (Finset α)).PairwiseDisjoint id)
    (len : ∀ c ∈ C, c.card = d) : (C.biUnion id).card = C.card * d := by
  rw [card_biUnion dis]
  exact (sum_congr rfl len).trans (by rw [sum_const, smul_eq_mul])

/-- The wide data alone determine the choice. Any subfamily of the specified
size among the qualifying cycles works, allowing a fixed ordering for ties. -/
theorem selectCycles (dis : (C : Set (Finset α)).PairwiseDisjoint id)
    (len : ∀ c ∈ C, c.card = d) (hd : 0 < d)
    (Z : α → ℝ) (hz : ∀ x ∈ C.biUnion id, 0 ≤ Z x) (hB : 0 < B)
    (h : ∑ x ∈ C.biUnion id, Z x ≤ 0.99993 * B * (C.biUnion id).card) :
    ∃ G ⊆ C, G.card = ⌈0.00001 * (C.biUnion id).card / (d : ℝ)⌉₊ ∧
      0.00001 * (C.biUnion id).card ≤ ((G.biUnion id).card : ℝ) ∧
      (∑ x ∈ G.biUnion id, Z x) ≤ 0.99996 * B * (G.biUnion id).card ∧
      ∀ c ∈ G, (∑ x ∈ c, Z x) ≤ 0.99996 * B * d ∧
        0.00004 * d ≤ ((c.filter fun x => Z x ≤ B).card : ℝ) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let T := C.filter fun c => (∑ x ∈ c, Z x) ≤ 0.99996 * B * d
  have nonneg (c) (hc : c ∈ C) : ∀ x ∈ c, 0 ≤ Z x :=
    fun x hx => hz x (mem_biUnion.mpr ⟨c, hc, hx⟩)
  have ht : 0.00002 * C.card ≤ (T.card : ℝ) := by
    apply many_small C (fun c => ∑ x ∈ c, Z x)
      (fun c hc => sum_nonneg (nonneg c hc)) (by positivity)
    rw [sum_biUnion dis, union_card dis len, Nat.cast_mul] at h
    simp only [id_eq] at h
    linarith only [h, show 0 ≤ B * C.card * d by positivity]
  have ht' : 0.00001 * (C.biUnion id).card / (d : ℝ) ≤ (T.card : ℝ) := by
    rw [div_le_iff₀ hd', union_card dis len, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [ht, Nat.cast_nonneg (α := ℝ) C.card]) hd'.le
  obtain ⟨G, hG, nG⟩ := exists_subset_card_eq (Nat.ceil_le.mpr ht')
  have sub : G ⊆ C := hG.trans (filter_subset _ _)
  have dis' : (G : Set (Finset α)).PairwiseDisjoint id :=
    fun _ hc _ hc' hne => dis (sub hc) (sub hc') hne
  have len' (c) (hc : c ∈ G) := len c (sub hc)
  have cap (c) (hc : c ∈ G) : (∑ x ∈ c, Z x) ≤ 0.99996 * B * d :=
    (mem_filter.mp (hG hc)).2
  refine ⟨G, sub, nG, ?_, ?_, ?_⟩
  · rw [union_card dis' len', Nat.cast_mul, nG, ← div_le_iff₀ hd']
    exact Nat.le_ceil _
  · rw [sum_biUnion dis', union_card dis' len', Nat.cast_mul]
    calc
      _ ≤ ∑ _c ∈ G, 0.99996 * B * d := sum_le_sum cap
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  · intro c hc
    refine ⟨cap c hc, ?_⟩
    rw [← len' c hc]
    apply many_small c Z (nonneg c (sub hc)) hB
    rw [len' c hc]
    linarith only [cap c hc]


/-- A segment of d consecutive iterates. -/
def orbitBlock (u : α → α) (d : ℕ) (x : α) : Finset α :=
  (range d).image fun j => u^[j] x

variable {u : α → α} {x y : α}

omit [DecidableEq α] in
lemma block_inj (hx : minimalPeriod u x = d) :
    Set.InjOn (fun j => u^[j] x) (range d) := by
  intro i hi j hj
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
    ((mem_range.mp hi).trans_eq hx.symm) ((mem_range.mp hj).trans_eq hx.symm)).mp

lemma block_card (hx : minimalPeriod u x = d) : (orbitBlock u d x).card = d := by
  rw [orbitBlock, card_image_of_injOn (block_inj hx), card_range]

lemma block_iterate (hd : 0 < d) (hx : minimalPeriod u x = d) (i : ℕ) :
    u^[i] x ∈ orbitBlock u d x := by
  refine mem_image.mpr ⟨i % d, mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
  rw [← hx, iterate_mod_minimalPeriod_eq]

lemma block_member (hd : 0 < d) (hx : minimalPeriod u x = d)
    (hy : y ∈ orbitBlock u d x) :
    minimalPeriod u y = d ∧ orbitBlock u d y = orbitBlock u d x := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  have hi : minimalPeriod u (u^[i] x) = d :=
    (minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp
      (hd.trans_eq hx.symm)) i).trans hx
  refine ⟨hi, eq_of_subset_of_card_le ?_ (by rw [block_card hi, block_card hx])⟩
  intro z hz
  obtain ⟨j, _, rfl⟩ := mem_image.mp hz
  rw [← iterate_add_apply]
  exact block_iterate hd hx _

/-- The colour class of least period d partitions into actual disjoint d-cycles. -/
lemma colour_partition (hd : 0 < d) (F : Finset α)
    (hF : ∀ x, x ∈ F ↔ minimalPeriod u x = d) :
    ∃ C : Finset (Finset α), C.biUnion id = F ∧
      (C : Set (Finset α)).PairwiseDisjoint id ∧ (∀ c ∈ C, c.card = d) ∧
      ∀ c ∈ C, ∀ x ∈ c, minimalPeriod u x = d ∧ orbitBlock u d x = c := by
  let C := F.image (orbitBlock u d)
  have hc (c) (h : c ∈ C) (x) (hx : x ∈ c) :
      minimalPeriod u x = d ∧ orbitBlock u d x = c := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    exact block_member hd ((hF y).mp hy) hx
  refine ⟨C, ?_, ?_, ?_, hc⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨c, h, hx⟩ := mem_biUnion.mp hx
      exact (hF x).mpr (hc c h x hx).1
    · intro hx
      exact mem_biUnion.mpr ⟨_, mem_image_of_mem (orbitBlock u d) hx,
        block_iterate hd ((hF x).mp hx) 0⟩
  · intro c h c' h' ne
    apply disjoint_left.mpr
    intro x hx hx'
    exact ne ((hc c h x hx).2.symm.trans (hc c' h' x hx').2)
  · intro c h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact block_card ((hF x).mp hx)

/-- Uniform shift in the interval 0 ≤ j < D. -/
noncomputable def shifted (u : α → α) (D : ℕ) (p : α → ℝ) (x : α) : ℝ :=
  (∑ j ∈ range D, p (u^[j] x)) / D

lemma block_sum (hx : minimalPeriod u x = d) (p : α → ℝ) (k : ℕ) :
    (∑ j ∈ range (k * d), p (u^[j] x)) =
      (k : ℝ) * ∑ y ∈ orbitBlock u d x, p y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift (j : ℕ) : u^[k * d + j] x = u^[j] x := by
      rw [add_comm, iterate_add_apply]
      have fix : u^[k * d] x = x := by
        rw [← hx, ← iterate_mod_minimalPeriod_eq, Nat.mul_mod_left, iterate_zero_apply]
      rw [fix]
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    simp_rw [hshift]
    exact (sum_image (f := p) (block_inj hx)).symm

/-- The final incomplete period is discarded. The explicit condition 4d ≤ D
suffices for the loss permitted by line 3028. -/
lemma shifted_lower (hd : 0 < d) (hD : 4 * d ≤ D)
    (hx : minimalPeriod u x = d) (p : α → ℝ) (hp : ∀ y, 0 ≤ p y)
    (h : 0.00004 * d ≤ ∑ y ∈ orbitBlock u d x, p y) :
    0.00003 ≤ shifted u D p x := by
  have Dpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have size : 3 * (D : ℝ) ≤ 4 * (D / d : ℕ) * (d : ℝ) := by
    have div : D < D / d * d + d := Nat.lt_div_mul_add hd
    have hnat : 3 * D ≤ 4 * (D / d) * d := by rw [mul_assoc]; omega
    exact_mod_cast hnat
  rw [shifted, le_div_iff₀ Dpos]
  calc
    _ ≤ (D / d : ℕ) * (0.00004 * (d : ℝ)) := by linarith only [size]
    _ ≤ (D / d : ℕ) * ∑ y ∈ orbitBlock u d x, p y :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = ∑ j ∈ range (D / d * d), p (u^[j] x) := (block_sum hx p _).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.div_mul_le_self D d)) (fun _ _ _ => hp _)


/-- At least four parts in 100000 of H are on cycles whose mean narrow
success is at least four parts in 100000. Equal lengths allow the equivalent
count of cycles. -/
lemma many_narrow_cycles (dis : (G : Set (Finset α)).PairwiseDisjoint id)
    (len : ∀ c ∈ G, c.card = d) (hd : 0 < d) (p : α → ℝ) (hp : ∀ x, p x ≤ 1)
    (h : 0.00009 * (G.biUnion id).card ≤ ∑ x ∈ G.biUnion id, p x) :
    0.00004 * G.card ≤
      ((G.filter fun c => 0.00004 * d ≤ ∑ x ∈ c, p x).card : ℝ) := by
  let loss (c : Finset α) := (d : ℝ) - ∑ x ∈ c, p x
  have nonneg (c) (hc : c ∈ G) : 0 ≤ loss c := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ _x ∈ c, (1 : ℝ) := sum_le_sum fun x _ => hp x
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, len c hc]
  have ht : 0.00004 * G.card ≤
      ((G.filter fun c => loss c ≤ 0.99996 * d).card : ℝ) := by
    apply many_small G loss nonneg (by positivity)
    rw [sum_biUnion dis, union_card dis len, Nat.cast_mul] at h
    simp only [id_eq] at h
    unfold loss
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith only [h, show 0 ≤ (G.card : ℝ) * d by positivity]
  refine ht.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro c hc
  obtain ⟨hc, hle⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨hc, ?_⟩
  unfold loss at hle
  linarith only [hle]

/-- Joint success at a letter, conditional on the wide data. The square is
the product of two independent narrow tests with the same law. -/
noncomputable def joint (u : α → α) (D : ℕ) (Z : α → ℝ) (B : ℝ)
    (p : α → ℝ) (x : α) : ℝ :=
  if Z x ≤ B then (shifted u D p x) ^ 2 else 0

omit [DecidableEq α] in
lemma joint_nonneg (u : α → α) (D : ℕ) (Z : α → ℝ) (B : ℝ) (p : α → ℝ) (x : α) :
    0 ≤ joint u D Z B p x := by
  unfold joint
  split <;> positivity

theorem shifted_coverage (dis : (G : Set (Finset α)).PairwiseDisjoint id)
    (len : ∀ c ∈ G, c.card = d) (hd : 0 < d) (hD : 4 * d ≤ D)
    (cyc : ∀ c ∈ G, ∀ x ∈ c, minimalPeriod u x = d ∧ orbitBlock u d x = c)
    (Z : α → ℝ) (wide : ∀ c ∈ G, 0.00004 * d ≤ ((c.filter fun x => Z x ≤ B).card : ℝ))
    (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hp' : ∀ x, p x ≤ 1)
    (h : 0.00009 * (G.biUnion id).card ≤ ∑ x ∈ G.biUnion id, p x) :
    0.00004 * 0.00004 * 0.00003 ^ 2 * (G.biUnion id).card ≤
      ∑ x ∈ G.biUnion id, joint u D Z B p x := by
  let J := G.filter fun c => 0.00004 * d ≤ ∑ x ∈ c, p x
  have count : 0.00004 * G.card ≤ (J.card : ℝ) :=
    many_narrow_cycles dis len hd p hp' h
  have on_cycle (c) (hc : c ∈ J) :
      0.00004 * d * 0.00003 ^ 2 ≤ ∑ x ∈ c, joint u D Z B p x := by
    obtain ⟨hc, hmean⟩ := mem_filter.mp hc
    calc
      _ ≤ ((c.filter fun x => Z x ≤ B).card : ℝ) * 0.00003 ^ 2 :=
        mul_le_mul_of_nonneg_right (wide c hc) (sq_nonneg _)
      _ = ∑ _x ∈ c.filter (fun x => Z x ≤ B), (0.00003 : ℝ) ^ 2 :=
        by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ c.filter (fun x => Z x ≤ B), joint u D Z B p x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hx, hz⟩ := mem_filter.mp hx
        obtain ⟨hper, hblock⟩ := cyc c hc x hx
        rw [joint, ite_eq_left hz]
        exact pow_le_pow_left₀ (by norm_num)
          (shifted_lower hd hD hper p hp (by rw [hblock]; exact hmean)) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => joint_nonneg _ _ _ _ _ _)
  rw [sum_biUnion dis, union_card dis len, Nat.cast_mul]
  calc
    _ ≤ (J.card : ℝ) * (0.00004 * d * 0.00003 ^ 2) := by
      linarith only [mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α := ℝ) d)]
    _ = ∑ _c ∈ J, (0.00004 : ℝ) * d * 0.00003 ^ 2 :=
      by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ J, ∑ x ∈ c, joint u D Z B p x := sum_le_sum on_cycle
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sum_nonneg fun _ _ => joint_nonneg _ _ _ _ _ _)


/-- Lines 3023–3028 and 3076. Selection precedes the choice of the narrow law.
The selected H has cardinality independent of the wide outcomes. The score p is
unshifted narrow success for that H. -/
theorem choose_for_wide (hd : 0 < d) (hD : 4 * d ≤ D)
    (F : Finset α) (hF : ∀ x, x ∈ F ↔ minimalPeriod u x = d)
    (Z : α → ℝ) (hZ : ∀ x ∈ F, 0 ≤ Z x) (hB : 0 < B)
    (h : ∑ x ∈ F, Z x ≤ 0.99993 * B * F.card) :
    ∃ H ⊆ F, H.card = ⌈0.00001 * F.card / (d : ℝ)⌉₊ * d ∧
      0.00001 * F.card ≤ (H.card : ℝ) ∧
      (∀ x ∈ H, ∀ i : ℕ, u^[i] x ∈ H) ∧
      (∑ x ∈ H, Z x) ≤ 0.99996 * B * H.card ∧
      ∀ p : α → ℝ, (∀ x, 0 ≤ p x) → (∀ x, p x ≤ 1) →
        0.00009 * H.card ≤ ∑ x ∈ H, p x →
        0.00001 * 0.00004 * 0.00004 * 0.00003 ^ 2 * F.card ≤
          ∑ x ∈ F, joint u D Z B p x := by
  obtain ⟨C, rfl, dis, len, cyc⟩ := colour_partition hd F hF
  obtain ⟨G, sub, nG, size, cost, good⟩ := selectCycles dis len hd Z hZ hB h
  have sub' : G.biUnion id ⊆ C.biUnion id := by
    intro x hx
    obtain ⟨c, hc, hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨c, sub hc, hx⟩
  have dis' : (G : Set (Finset α)).PairwiseDisjoint id :=
    fun _ hc _ hc' hne => dis (sub hc) (sub hc') hne
  have len' (c) (hc : c ∈ G) := len c (sub hc)
  refine ⟨G.biUnion id, sub', ?_, size, ?_, cost, ?_⟩
  · rw [union_card dis' len', nG]
  · intro x hx i
    obtain ⟨c, hc, hx⟩ := mem_biUnion.mp hx
    obtain ⟨hper, heq⟩ := cyc c (sub hc) x hx
    exact mem_biUnion.mpr ⟨c, hc, heq ▸ block_iterate hd hper i⟩
  · intro p hp hp' hmean
    have cover := shifted_coverage dis' len' hd hD (fun c hc => cyc c (sub hc))
      Z (fun c hc => (good c hc).2) p hp hp' hmean
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub'
      (fun x _ _ => joint_nonneg u D Z B p x))
    linarith only [cover, size]

end Six.PromoCycles
end

section
/- Six/PromoWide.lean -/
/-!
Finite wide-first paired continuation bound, paper.tex 3006–3076.
The two narrow tests are functions of the current history. All wide data are
fixed at the start of the tail, so their weights have no history argument.
-/
noncomputable section

namespace Six.PromoWide
open Finset Real PromoRecords PromoMeans

variable {H A : Type*} {t a m : ℕ}

/-- Weight in paper.tex 3044–3048. -/
def weight (a : ℕ) (p : A → Fin t → ℝ) (q q' : H → A → ℝ) (s : H) (x : A) : ℝ :=
  q s x * q' s x * factor a (p x)

/-- The exact cost on the actual pairs includes the subset-averaged wide loss. -/
def price (a : ℕ) (p : A → Fin t → ℝ) (q q' : H → A → ℝ) (s : H) (x : A) : ℝ :=
  -log (q s x) + -log (q' s x) + -log (factor a (p x))

theorem price_bound (ha : a ≤ t) (p : A → Fin t → ℝ) (q q' : H → A → ℝ)
    (hp : ∀ x i, 0 < p x i) (hq : ∀ s x, 0 < q s x) (hq' : ∀ s x, 0 < q' s x)
    (s : H) (x : A) : exp (-price a p q q' s x) ≤ weight a p q q' s x := by
  have hw := mul_pos (mul_pos (hq s x) (hq' s x)) (factor_pos ha (p x) (hp x))
  rw [weight, ← log_le_log_iff (exp_pos _) hw, log_exp,
    log_mul (mul_pos (hq s x) (hq' s x)).ne' (factor_pos ha (p x) (hp x)).ne',
    log_mul (hq s x).ne' (hq' s x).ne']
  unfold price
  linarith only

def leftLoss (q : H → A → ℝ) (s : H) (r : A × A) : ℝ := -log (q s r.1)
def rightLoss (q : H → A → ℝ) (s : H) (r : A × A) : ℝ := -log (q s r.2)
def wideLoss (a : ℕ) (p : A → Fin t → ℝ) (_s : H) (r : A × A) : ℝ :=
  -log (factor a (p r.1)) + -log (factor a (p r.2))

theorem price_sum (next : H → A × A → H) (a : ℕ) (p : A → Fin t → ℝ)
    (q q' : H → A → ℝ) (h : H) (r : Fin m → A × A) :
    along next (fun s z => price a p q q' s z.1 + price a p q q' s z.2) h r =
      along next (leftLoss q) h r + along next (rightLoss q) h r +
      along next (leftLoss q') h r + along next (rightLoss q') h r +
      along next (wideLoss a p) h r := by
  induction m generalizing h with
  | zero => simp [along]
  | succ m ih =>
    simp only [along, ih]
    unfold price leftLoss rightLoss wideLoss
    ring

/-- In the paper m = ℓ - h₀, b is the normalisation exponent times log n with
the Markov allowance included, v = β log n, K = ξ U log(ℓ/h₀) plus a deviation.
The initial term 2m log F counts the new independent draws. The bound includes
the cases a = 0 and t = 0. -/
theorem tail_count [Fintype A] [Nonempty A] (next : H → A × A → H)
    (ha : a ≤ t) (p : A → Fin t → ℝ) (q q' : H → A → ℝ)
    (hp : ∀ x i, 0 < p x i) (hq : ∀ s x, 0 < q s x) (hq' : ∀ s x, 0 < q' s x)
    (h : H) (S : Finset (Fin m → A × A)) {F b v K J : ℝ}
    (hN : ∀ r ∈ S, along next (fun s _ => normalizer (weight a p q q') s) h r ≤
        m * exp (log F + b))
    (h₁ : ∀ r ∈ S, along next (leftLoss q) h r ≤ K)
    (h₂ : ∀ r ∈ S, along next (rightLoss q) h r ≤ K)
    (h₃ : ∀ r ∈ S, along next (leftLoss q') h r ≤ K)
    (h₄ : ∀ r ∈ S, along next (rightLoss q') h r ≤ K)
    (hW : ∀ r ∈ S, along next (wideLoss a p) h r ≤ 2 * m * (a * v) + J) :
    (S.card : ℝ) ≤ exp (2 * m * log F + 2 * m * (b + a * v) + 4 * K + J) := by
  have bound : ∀ r ∈ S,
      along next (fun s z => price a p q q' s z.1 + price a p q q' s z.2) h r ≤
        4 * K + 2 * m * (a * v) + J := by
    intro r hr
    rw [price_sum]
    linarith only [h₁ r hr, h₂ r hr, h₃ r hr, h₄ r hr, hW r hr]
  apply le_trans (paired_count next _ _ (price_bound ha p q q' hp hq hq') h S hN bound)
  exact le_of_eq (congrArg exp (by ring))

/-- Selecting whole cycles provides both the true-answer threshold and the
mean bound for the charge used in the continuation estimate. -/
theorem select_for_tail [DecidableEq A] {C : Finset (Finset A)} {d : ℕ}
    (dis : (C : Set (Finset A)).PairwiseDisjoint id) (len : ∀ c ∈ C, c.card = d)
    (hd : 0 < d) (ha : a ≤ t) (p : A → Fin t → ℝ)
    (hp : ∀ x i, 0 < p x i) (hp' : ∀ x i, p x i ≤ 1)
    {v : ℝ} (hv : 0 < t * v)
    (h : ∑ x ∈ C.biUnion id, -log (∏ i, p x i) ≤ 0.99993 * (t * v) * (C.biUnion id).card) :
    ∃ G ⊆ C, G.card = ⌈0.00001 * (C.biUnion id).card / (d : ℝ)⌉₊ ∧
      0.00001 * (C.biUnion id).card ≤ ((G.biUnion id).card : ℝ) ∧
      (∑ x ∈ G.biUnion id, -log (factor a (p x))) ≤ (G.biUnion id).card * (a * v) ∧
      (∑ x ∈ G.biUnion id, -log (∏ i, p x i)) ≤ (G.biUnion id).card * (t * v) ∧
      ∀ c ∈ G, 0.00004 * d ≤ ((c.filter fun x => exp (-(t * v)) ≤ ∏ i, p x i).card : ℝ) := by
  have pos (x : A) : 0 < ∏ i, p x i := prod_pos fun i _ => hp x i
  have hz (x : A) (_ : x ∈ C.biUnion id) : 0 ≤ -log (∏ i, p x i) :=
    neg_nonneg.mpr (log_nonpos (pos x).le
      (prod_le_one₀ (fun i _ => (hp x i).le) fun i _ => hp' x i))
  obtain ⟨G, hG, ng, cg, hg, hc⟩ :=
    PromoCycles.selectCycles dis len hd (fun x => -log (∏ i, p x i)) hz hv h
  have gbound : ∑ x ∈ G.biUnion id, -log (∏ i, p x i) ≤ (G.biUnion id).card * (t * v) := by
    linarith only [hg, mul_nonneg hv.le (Nat.cast_nonneg (α := ℝ) (G.biUnion id).card)]
  refine ⟨G, hG, ng, cg, sum_neg_log_factor_le _ ha p (fun x _ => hp x) v gbound,
    gbound, ?_⟩
  intro c hcg
  refine (hc c hcg).2.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x hx
  obtain ⟨hx', hx''⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx', (le_log_iff_exp_le (pos x)).mp (by linarith only [hx''])⟩

end Six.PromoWide
end
end

section
/- Six/PromoDecoder.lean -/
/-! Decoding a pair of training lists. Paper.tex 1950–1958, 1974–1984,
2005–2011 and 3042–3058. The state stores the already recorded rounds and
an arbitrary padding tuple. Both scores in one round see the same state. -/

noncomputable section

namespace Six.PromoDecoder
open Finset Real PromoInsert PromoExposure PromoDiagonal PromoRecords PromoWide

variable {m j k : ℕ} {A X α β : Type*}

abbrev State (m : ℕ) (A : Type*) := ℕ × (Fin m → A)

/-- Fill all still unknown positions with a fixed tuple. -/
abbrev view (pad : Fin m → A) (j : ℕ) (r : Fin m → A) : State m A :=
  (j, fun i => if i.val < j then r i else pad i)

def advance (s : State m A) (a : A) : State m A :=
  (s.1 + 1, fun i => if i.val = s.1 then a else s.2 i)

theorem advance_view (pad r : Fin m → A) (i : Fin m) :
    advance (view pad i.val r) (r i) = view pad (i.val+1) r := by
  refine Prod.ext rfl ?_
  funext l
  by_cases he : l = i
  · subst l; simp [advance]
  · have hn : l.val ≠ i.val := fun h => he (Fin.ext h)
    have he' : l.val < i.val+1 ↔ l.val < i.val := by omega
    simp only [advance, hn, ite_false, he']

def segment (j k : ℕ) (e : j+k = m) (r : Fin m → A) (l : Fin k) : A :=
  r ⟨j+l.val, by omega⟩

theorem along_segment (pad r : Fin m → A) (charge : State m A → A → ℝ)
    (e : j + k = m) :
    along advance charge (view pad j r) (segment j k e r) =
      ∑ i ∈ rounds j m, charge (view pad i.val r) (r i) := by
  induction k generalizing j with
  | zero =>
    have he : rounds j m = ∅ := by
      ext i; simp [rounds]; omega
    simp [along, he]
  | succ k ih =>
    let i : Fin m := ⟨j, by omega⟩
    have he : rounds j m = insert i (rounds (j+1) m) := by
      ext l
      simp only [rounds, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      change j ≤ l.val ↔ l.val = j ∨ j+1 ≤ l.val
      omega
    have hi : i ∉ rounds (j+1) m := by simp [rounds, i]
    have e' : j+1+k = m := by omega
    have ht : Fin.tail (segment j (k+1) e r) = segment (j+1) k e' r := by
      funext l
      exact congrArg r (Fin.ext (show j+(l.val+1) = j+1+l.val by omega))
    rw [he, sum_insert hi, along, ht, show segment j (k+1) e r 0 = r i by rfl]
    change charge (view pad i.val r) (r i) + along advance charge
      (advance (view pad i.val r) (r i)) _ = _
    rw [advance_view, ih e']

abbrev Letter (α β : Type*) := α × β
abbrev Round (α β : Type*) := Letter α β × Letter α β
abbrev History (m : ℕ) (α β : Type*) := State m (Round α β)

def record (f : X → α) (M : α → β) (x : X) : Letter α β := (f x, M (f x))

def paired (f : X → α) (M : α → β) (x : PromoCross.TwoLists m X) (i : Fin m) : Round α β :=
  (record f M (x.1 i), record f M (x.2 i))

/-- The history observed by one test, with one proposed next pair. -/
def window (pick : Round α β → Letter α β) (s : History m α β) (a : Letter α β)
    (l : Fin (s.1 + 1)) : Letter α β :=
  if e : l.val < s.1 ∧ l.val < m then pick (s.2 ⟨l.val, e.2⟩) else a

theorem window_view (pick : Round α β → Letter α β) (pad r : Fin m → Round α β)
    (a : Letter α β) (i : Fin m) :
    window pick (view pad i.val r) a = Function.update (pick ∘ r) i a ∘ incl i := by
  funext l
  have hh : l.val ≤ i.val := Nat.le_of_lt_succ l.isLt
  rcases hh.eq_or_lt with he | hl
  · have eq : incl i l = i := Fin.ext he
    rw [Function.comp_apply, eq, Function.update_self]
    simp [window, view, he]
  · have ne : incl i l ≠ i := fun e => hl.ne (congrArg (@Fin.val m) e)
    have lt : l.val < m := hl.trans i.isLt
    rw [Function.comp_apply, Function.update_of_ne ne]
    simp [window, view, hl, lt, incl]

variable [DecidableEq α] [Fintype α] [DecidableEq β]

/-- One narrow test. Q acts on the stored outputs, σ on the stored inputs.
The mask M and the actual word g are not required to compute this score. -/
def query (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick : Round α β → Letter α β) (σ : α → α) (Q : β → β)
    (s : History m α β) (a : Letter α β) : ℝ :=
  let v := window pick s a
  predict (candidates (restrictions e B) (fun l => Q (v l).2))
    (fun l => σ (v l).1) (1/N) (Fin.last s.1) (σ a.1)

theorem query_pos [Nonempty α] (e : α ↪ β) (B : Finset (Equiv.Perm β)) {N : ℝ}
    (hN : 1 < N) (pick : Round α β → Letter α β) (σ : α → α) (Q : β → β)
    (s : History m α β) (a : Letter α β) : 0 < query e B N pick σ Q s a :=
  predict_pos _ _ _ _ (one_div_pos.mpr (zero_lt_one.trans hN))
    ((div_le_iff₀ (zero_lt_one.trans hN)).mpr (by simpa using hN.le))

/-- On true histories the substitution in the paper recovers the insertion loss.
The next occurrence y may come from either training list. -/
theorem query_actual (e : α ↪ β) (B : Finset (Equiv.Perm β)) (N : ℝ)
    (pick : Round α β → Letter α β) (σ : α → α) (Q : β → β) (g : Equiv.Perm β)
    (f : X → α) (M : α → β) (hQ : ∀ x, Q (M x) = g (e (σ x)))
    (pad r : Fin m → Round α β) (x : Fin m → X) (y : X)
    (hr : ∀ j, pick (r j) = record f M (x j)) (i : Fin m) :
    -log (query e B N pick σ Q (view pad i.val r) (record f M y)) =
    lastLoss (trainingLoss (σ ∘ f) e B g N) i (Function.update x i y) := by
  let a := Function.update x i y
  have hw : window pick (view pad i.val r) (record f M y) = record f M ∘ (a ∘ incl i) := by
    rw [window_view]
    funext l
    by_cases he : incl i l = i
    · simp [a, he]
    · simp [a, he, hr]
  unfold query
  rw [hw]
  dsimp only [lastLoss, trainingLoss, record, Function.comp_apply, view, a]
  simp only [hQ, show incl i (Fin.last i.val) = i from rfl, Function.update_self]
  rfl

end Six.PromoDecoder
end
end
