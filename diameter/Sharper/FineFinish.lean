import FineStart
import FineClose

/-! Count the powers of the same short step until the walk mixes the group.
The additive term covers the accumulated rounding of block lengths. -/
noncomputable section
open Real Equiv Filter GroupDiameter Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.FineFinish
variable {n t : ℕ} {a : ℝ}

def Climb : Prop :=
  ∀ {n t : ℕ}, Room n → PastThreshold n t →
    (8/100:ℝ)*log (n:ℝ) ≤ log (t:ℝ) → ∀ m : ℕ,
      ∃ q : ℕ, log ((q:ℝ)+10^14) ≤ log ((m:ℝ)+10^14) +
          2000002/1000000 * log (n:ℝ) * (log (log n) - log (log t)) ∧
        ∀ ν : Law (Perm (Fin n)), PositiveDefinite ν → Mixes (ν^m) t → Mixes (ν^q) (n/3)

lemma starting_power {m : ℕ} (past : PastThreshold n t) (ha : 0 < a)
    (hl : a * log (n:ℝ) ≤ log (t:ℝ)) {q : ℕ}
    (steps : log ((q:ℝ)+10^14) ≤ log ((m:ℝ)+10^14) +
        2000002/1000000 * log (n:ℝ) * (log (log n) - log (log t))) :
    (q:ℝ) ≤ ((m:ℝ)+10^14)*(n:ℝ)^(2000002/1000000 * log (1/a)) := by
  have l := past.log_n_pos
  have diff : log (log n) - log (log t) ≤ log (1/a) := by
    rw [one_div, log_inv]
    have b := log_le_log (mul_pos ha l) hl
    rw [log_mul ha.ne' l.ne'] at b
    linarith only [b]
  apply le_trans (show (q:ℝ) ≤ (q:ℝ)+10^14 by linarith)
  rw [← log_le_log_iff (by positivity) (by have := past.n_pos;positivity),
      log_mul (by positivity) (rpow_pos_of_pos past.n_pos _).ne',log_rpow past.n_pos]
  linarith only [steps,mul_le_mul_of_nonneg_left diff l.le]


theorem finish (climb : Climb) : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ → FineStart.Start S → diam S ≤ (n:ℝ)^(5:ℝ) := by
  obtain ⟨l,_,C,whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,absorb ((10^14+1)*(l:ℝ)) (by norm_num : (0:ℝ)<1/1000000),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop C)] with n hn small big
  intro S gen h
  obtain ⟨t,m,a,d,μ,past,ha,hl,hd,hm,pay,supp,coll⟩ := h
  have ready : (8/100:ℝ)*log (n:ℝ) ≤ log (t:ℝ) := by
    linarith only [hl,mul_le_mul_of_nonneg_right ha hn.plus.le]
  obtain ⟨q,hq,all⟩ := climb hn past ready m
  let η := symmetrize μ ^ q
  have m1 : Mixes η (n/3) := all _ (positiveDefinite_symmetrize _) ⟨past.le,coll⟩
  have u := whole n (by have := hn.size;omega) (List.replicate l η)
    (by intro ν hν;rw [(List.mem_replicate.mp hν).2];exact m1) (by simp)
  rw [List.prod_replicate] at u
  unfold η at u
  rw [←pow_mul] at u
  rw [show (5:ℝ) = 3+2 by norm_num,rpow_add hn.pos,Real.rpow_ofNat (n:ℝ) 2]
  apply FineClose.cover_three hn gen (sq_nonneg _) supp u ((div_lt_one hn.pos).mpr big)
  have num := starting_power past (lt_of_lt_of_le (by norm_num) ha) hl hq
  have first : (m:ℝ)+10^14 ≤ (10^14+1)*(n:ℝ)^d := by
    linarith only [hm,one_le_rpow hn.one.le hd]
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right num (Nat.cast_nonneg l)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right first
    (rpow_pos_of_pos hn.pos _).le) (Nat.cast_nonneg l)).trans
  rw [show (10^14+1)*(n:ℝ)^d*(n:ℝ)^(2000002/1000000*log (1/a))*(l:ℝ) =
      (10^14+1)*(l:ℝ)*((n:ℝ)^d*(n:ℝ)^(2000002/1000000*log (1/a))) by ring]
  apply (mul_le_mul_of_nonneg_right small (by positivity)).trans
  rw [← rpow_add hn.pos,← rpow_add hn.pos]
  exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith only [pay])


end Diameter250.Faster.Independent.FineFinish
end
