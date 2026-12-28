import Six.PromoExposure
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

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
