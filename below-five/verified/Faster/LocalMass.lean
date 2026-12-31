import Reduction.Laws

/-!
# Local mass on a finite action

At a radius where the ball at most doubles, every point in the smaller
ball has its entire one-step neighbourhood in the larger ball.
-/

open Finset Babai Vtlean.NonVN

namespace Diameter250.Faster

private lemma doubling_index {L : ℕ} (hl : 0 < L) (b : ℕ → ℝ)
    (first : 1 ≤ b 0) (last : b L ≤ (2:ℝ)^L) :
    ∃ i < L, b (i+1) ≤ 2*b i := by
  by_contra! rise
  have strict (j : ℕ) (hj : j < L) : (2:ℝ)^(j+1) < b (j+1) := by
    induction j with
    | zero =>
      rw [pow_succ',pow_zero]
      exact (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ) ≤ 2)).trans_lt (rise 0 hj)
    | succ j ih =>
      rw [pow_succ' (2:ℝ) (j+1)]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)).le
        (by norm_num : (0:ℝ) ≤ 2)).trans_lt (rise (j+1) hj)
  have d := strict (L-1) (by omega)
  rw [show L-1+1 = L by omega] at d
  exact last.not_gt d

theorem local_mass {G X : Type*} [Group G] [Fintype X] [MulAction G X]
    {S : Finset G} {r : ℝ} {L : ℕ} (hr : 1 ≤ r) (hl : 0 < L)
    (size : (Fintype.card X:ℝ) ≤ (2:ℝ)^L) (w : X → ℝ) (wn : ∀ x, 0 ≤ w x)
    (hm : ∀ x, 1 ≤ w x * ((reachable S x r).card:ℝ)) (x : X) :
    (1:ℝ)/2 ≤ ∑ y ∈ reachable S x ((L:ℝ)*r), w y := by
  let B (i : ℕ) := reachable S x ((i:ℝ)*r)
  have r0 := zero_le_one.trans hr
  have pos (i : ℕ) : 0 < (B i).card := Finset.card_pos.mpr ⟨x,reachable_self _ _ _⟩
  obtain ⟨i,hi,dbl⟩ := doubling_index hl (fun i => ((B i).card:ℝ))
    (Nat.one_le_cast.mpr (pos 0)) ((Nat.cast_le.mpr (card_le_univ (B L))).trans size)
  have inside (y : X) (hy : y ∈ B i) : reachable S y r ⊆ B (i+1) := by
    obtain ⟨g,hg,ex⟩ := mem_reachable.mp hy
    intro z hz
    obtain ⟨h,hh,ey⟩ := mem_reachable.mp hz
    refine mem_reachable.mpr ⟨h*g,?_,by rw [mul_smul,ex,ey]⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact mem_ball_mul r0 (by positivity) hh hg
  have each (y : X) (hy : y ∈ B i) : 1 ≤ w y * (2*((B i).card:ℝ)) :=
    (hm y).trans (mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (card_le_card (inside y hy))).trans dbl) (wn y))
  have total := Finset.sum_le_sum each
  rw [sum_const,nsmul_eq_mul,mul_one,← sum_mul] at total
  have sub : B i ⊆ B L :=
    reachable_mono S x (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) r0)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => wn y))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr (pos i))
  linarith only [total]

end Diameter250.Faster
