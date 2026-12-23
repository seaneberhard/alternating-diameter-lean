import Improved.Dyadic

/-!
# Size and length budgets for the cover

The single-prime batches can be made globally. For the pairs use the dyadic
construction. In both counts the budget is proportional to t / log n.
-/
noncomputable section
open Real Finset Babai.Lengths
namespace Diameter250.Cover
variable {n t H : ℕ}

structure Range (n t : ℕ) : Prop where
  big : log (n:ℝ)^2 ≤ (t:ℝ)
  small : log (t:ℝ) ≤ 51/100 * log (n:ℝ)
  le : t ≤ n
  pos : 0 < t

structure Cut (n H : ℕ) : Prop where
  dyadic : Babai.Lengths.Scale H
  lo : 14/5 * log (n:ℝ) ≤ (H:ℝ)
  hi : (H:ℝ) ≤ 28/5 * log (n:ℝ)
  big : 10000 ≤ H

lemma cut_exists (hn : Room n) : ∃ H : ℕ, Cut n H := by
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near
    (by linarith [hn.L] : 1 ≤ 28/5 * log (n:ℝ)) (by norm_num : (1:ℝ) < 2)
  rw [pow_succ] at hj
  refine ⟨2^i,⟨i,rfl⟩,?_,?_,?_⟩
  · push_cast; linarith
  · push_cast; exact hi
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    linarith [hn.L]

lemma Cut.cost (hH : Cut n H) (hn : Room n) :
    2^(8*H) ≤ n^32 ∧ 2^(12*H) ≤ n^49 := by
  have h := hn.pos
  have v : H * log 2 ≤ 4*log (n:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg H),hH.hi,hn.plus]
  constructor <;>
    apply Nat.cast_le (α:=ℝ) |>.mp <;> push_cast <;>
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow] <;>
    push_cast <;> linarith [hn.plus]

def Single (n t : ℕ) (D : Finset ℕ) : Prop :=
  ∀ p, p.Prime → p ≤ t → ∃ b ∈ D, 0 < b ∧ p ∣ b ∧ b ≤ n^15*p

lemma single_batch (hn : Room n) (t : ℕ) :
    ∃ D : Finset ℕ, log (n:ℝ)*D.card ≤ log (n:ℝ)+94/1000*t ∧ Single n t D := by
  let T := (range (t+1)).filter Nat.Prime
  have ht : ∀ p ∈ T, 0 < p := fun _ hp => (mem_filter.mp hp).2.pos
  have h : 1 < n := by have := hn.size; omega
  obtain ⟨D,hd,hc⟩ := batches T ht (one_lt_pow₀ h (by decide : (15:ℕ)≠0))
  refine ⟨D,?_,fun p pr lo => hc p (mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩)⟩
  have hu : (n^15)^D.card ≤ n^15 * 4^t := hd.trans (Nat.mul_le_mul_left _ (primorial_le_four_pow t))
  have h' := hn.pos
  have l := log_le_log (by positivity)
    (show ((n:ℝ)^15)^D.card ≤ (n:ℝ)^15 * 4^t by exact_mod_cast hu)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow,
    show (4:ℝ)=2^2 by norm_num,log_pow] at l
  push_cast at l
  linarith only [l,mul_le_mul_of_nonneg_right log_two_lt_d9.le (Nat.cast_nonneg t)]

lemma scales_bound (hn : Room n) (ht : Range n t) (H : ℕ) :
    ((scales H t).card:ℝ) ≤ 75/100 * log (n:ℝ) := by
  have hc : ((scales H t).card:ℝ) ≤ Nat.log 2 t + (1:ℝ) := by exact_mod_cast scales_card H t
  linarith only [hc,hn.L,ht.small,log_nat_bound ht.pos,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (Nat.log 2 t))]

lemma double_budget (hn : Room n) (ht : Range n t) (hh : Cut n H)
    {d : Data H} (hd : Efficient d) :
    log (n:ℝ)*(d.double t).card ≤ 192/1000 * t := by
  have hb : (H:ℝ)*H*(d.double t).card ≤ (scales H t).card*(2*(t:ℝ)) :=
    by exact_mod_cast double_count hd t
  have hl := hn.plus
  have hh2 := mul_self_le_mul_self (by positivity) hh.lo
  apply le_of_mul_le_mul_left _ hl
  linarith only [mul_le_mul_of_nonneg_right hh2 (Nat.cast_nonneg (d.double t).card),
    hb,mul_le_mul_of_nonneg_right (scales_bound hn ht H) (Nat.cast_nonneg t),
    mul_nonneg hl.le (Nat.cast_nonneg t)]

lemma bad_budget (hh : Cut n H) (t : ℕ) :
    log (n:ℝ)*(bad t H).card ≤ 4/1000 * t := by
  have h : 100*(H:ℝ)*(bad t H).card ≤ t := by exact_mod_cast bad_count t H
  linarith only [h,mul_le_mul_of_nonneg_right hh.lo (Nat.cast_nonneg (bad t H).card),
    Nat.cast_nonneg (α:=ℝ) t]

end Diameter250.Cover
