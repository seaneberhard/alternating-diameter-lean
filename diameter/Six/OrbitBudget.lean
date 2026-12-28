import Six.OrbitExactTree

/-! Cost of repeated exact routings and conversions, paper.tex lines
1035–1044 and 1695–1699. The log-log term in the induction hypothesis
pays for constants and ceilings at every intermediate size. -/
noncomputable section
open Real Diameter250 Babai.Alt
open Six.OrbitExactTree

namespace Six.OrbitBudget
variable {n k : ℕ} {u : ℝ}

def size (n : ℕ) (u : ℝ) := ⌈(n:ℝ)^u⌉₊

def fee (n k : ℕ) := 3.715 * log (k:ℝ) + 100 * log (log (k:ℝ)) * log (log (n:ℝ))

lemma smaller (hn : Tall n) (hk : start n ≤ k) :
    4*required n k < k := by
  have kp : 0 < k := by have := hn.start_low; omega
  have l := hn.plus
  have h : log ((4*required n k:ℕ):ℝ) < log (k:ℝ) := by
    linarith only [(logarithms hn hk).1,lower hn hk,hn.deep]
  exact Nat.cast_lt.mp ((log_lt_log_iff (by unfold required; positivity) (by positivity)).mp h)

lemma one (hn : Tall n) (hk : start n ≤ k) : 1 ≤ price n k := by
  have kp : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr (by have := hn.start_low; omega)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) kp)
    (one_le_pow₀ (by norm_num))) (by linarith only [hn.L])

lemma pays (hn : Tall n) (hk : start n ≤ k) : price n k ≤ exp (fee n k) := by
  have e := lower hn hk
  have f : 0 ≤ log (log (k:ℝ)) := log_nonneg (by linarith only [e,hn.deep])
  rw [← log_le_log_iff (zero_lt_one.trans_le (one hn hk)) (exp_pos _),log_exp,fee]
  linarith only [e,hn.deep,(logarithms hn hk).2,
    mul_nonneg f (show 0 ≤ log (log (n:ℝ)) by linarith only [hn.deep])]

lemma descending (hn : Tall n) (hk : start n ≤ k)
    (active : start n < required n k) :
    log (price n k) + log (40000 * (required n k:ℝ) * log (n:ℝ)) +
      fee n (4*required n k) ≤ fee n k := by
  let q := 4*required n k
  have hq : start n ≤ q := by unfold q; omega
  have lk : 0 < log (k:ℝ) := by linarith only [lower hn hk,hn.deep]
  have lq : 0 < log (q:ℝ) := by linarith only [lower hn hq,hn.deep]
  obtain ⟨a,b⟩ := logarithms hn hk
  have lo : log (q:ℝ) ≤ 0.85*log (k:ℝ) := by
    unfold q; linarith only [lower hn hk,a]
  have ll : log (log (q:ℝ)) ≤ log (log (k:ℝ)) - 0.15 := by
    have z := log_le_sub_one_of_pos (div_pos lq lk)
    rw [log_div lq.ne' lk.ne'] at z
    linarith only [z,(div_le_iff₀ lk).mpr lo]
  have e : log (40000*(required n k:ℝ)*log (n:ℝ)) ≤ log (q:ℝ)+2*log (log (n:ℝ)) := by
    have t : 0 < (required n k:ℝ) := Nat.cast_pos.mpr (by omega)
    rw [log_mul (by positivity) hn.plus.ne',log_mul (by norm_num) t.ne']
    have u := log_le_log t (Nat.cast_le.mpr (show required n k ≤ q by unfold q; omega))
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<40000),u,hn.deep]
  change log (q:ℝ) ≤ _ at a
  change _ + fee n q ≤ _
  unfold fee
  linarith only [a,b,e,lk,hn.deep,mul_le_mul_of_nonneg_right ll
    (show 0 ≤ log (log (n:ℝ)) by linarith only [hn.deep])]

lemma magnitude (hn : Tall n) (hu : 0.0107 ≤ u) (hu' : u ≤ 0.05295) :
    start n ≤ size n u ∧ 2*size n u ≤ n ∧
    log (size n u:ℝ) ≤ u*log (n:ℝ) + 1 := by
  have p : 0 < (n:ℝ)^u := rpow_pos_of_pos hn.pos _
  have up : (size n u:ℝ) ≤ 2*(n:ℝ)^u :=
    (Nat.ceil_lt_add_one p.le).le.trans
      (by linarith only [one_le_rpow hn.one.le (by linarith only [hu] : 0 ≤ u)])
  have pl : u*log (n:ℝ) ≤ log (size n u:ℝ) := by
    rw [← log_rpow hn.pos]
    exact log_le_log p (Nat.le_ceil _)
  have sz : 0 < (size n u:ℝ) := p.trans_le (Nat.le_ceil _)
  have ph := log_le_log sz up
  rw [log_mul (by norm_num) p.ne',log_rpow hn.pos] at ph
  refine ⟨?_,?_,by linarith only [ph,log_two_lt_d9]⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    apply hn.start_le.trans
    rw [← log_le_log_iff (by have := hn.plus; positivity) sz,log_pow]
    push_cast
    linarith only [hn.logs,pl,hn.plus,mul_le_mul_of_nonneg_right hu hn.plus.le]
  · have h : 2*(size n u:ℝ) ≤ n := by
      rw [← log_le_log_iff (mul_pos (by norm_num) sz) hn.pos,
        log_mul (by norm_num) sz.ne']
      linarith only [ph,log_two_lt_d9,hn.L,mul_le_mul_of_nonneg_right hu' hn.plus.le]
    exact_mod_cast h




lemma top (hn : Tall n) (hu : 0.0107 ≤ u) (hu' : u ≤ 0.05295) :
    fee n (size n u) ≤ (3.715*u + 0.00001)*log (n:ℝ) := by
  obtain ⟨kl,kh,cap⟩ := magnitude hn hu hu'
  have lp := hn.plus
  have pp : 0 < log (log (n:ℝ)) := by linarith only [hn.deep]
  have bound : 10^9*log (log (n:ℝ))^2 ≤ log (n:ℝ) := by
    have a : log (log (n:ℝ)) / 3 ≤ exp (log (log (n:ℝ)) / 3) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have b := pow_le_pow_left₀ (by positivity) a 3
    rw [← Real.exp_nat_mul,show ((3:ℕ):ℝ)*(log (log (n:ℝ))/3)=log (log (n:ℝ)) by
        push_cast; ring,exp_log lp] at b
    linarith only [b,mul_le_mul_of_nonneg_right hn.deep (sq_nonneg (log (log (n:ℝ)))),
      sq_nonneg (log (log (n:ℝ)))]
  have logp : 0 < log (size n u:ℝ) := by linarith only [lower hn kl,pp]
  have le : log (log (size n u:ℝ)) ≤ log (log (n:ℝ)) :=
    log_le_log logp (log_le_log (Nat.cast_pos.mpr (by have := hn.start_low; omega) :
      0 < (size n u:ℝ)) (Nat.cast_le.mpr (by omega)))
  unfold fee
  linarith only [cap,bound,hn.long,mul_le_mul_of_nonneg_right le pp.le]

lemma turns_fit (hn : Tall n) (hu : 0.0107 ≤ u) (hu' : u ≤ 0.05295)
    (hk : start n ≤ k) (hi : k ≤ size n u) :
    (2:ℝ)^turns k ≤ (n:ℝ)^(0.01595:ℝ) := by
  have e : 1 ≤ k := by have := hn.start_low; omega
  have lo : 0 < (k:ℝ) := Nat.cast_pos.mpr e
  have ub := (log_le_log lo (Nat.cast_le.mpr hi)).trans (magnitude hn hu hu').2.2
  rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos hn.pos _),log_rpow hn.pos]
  linarith only [(logs e).2,ub,mul_le_mul_of_nonneg_right hu' hn.plus.le,hn.long]

end Six.OrbitBudget
