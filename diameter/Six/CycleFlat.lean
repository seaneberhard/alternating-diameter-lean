import Six.CycleLarge

/-! A radius with little growth at the conjugation scale,
paper.tex lines 244–249. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Diameter250
open Six.CycleBreak Six.CycleCentral Six.CycleLarge
namespace Six.CycleFlat
variable {n : ℕ} {S : Finset (A n)} {x : A n}

def steps (n : ℕ) := ⌈(n:ℝ)^(1001/1000000:ℝ)⌉₊
def rad (n i : ℕ) := R n + i*(2*R n)

lemma radius_bound (hn : Room n) : rad n (steps n) ≤ cap n := by
  have np := hn.pos
  have rp : 0 ≤ R n := by unfold R; positivity
  have a : 1 ≤ (n:ℝ)^(1001/1000000:ℝ) := one_le_rpow hn.one.le (by norm_num)
  have hi : (steps n:ℝ) ≤ 2*(n:ℝ)^(1001/1000000:ℝ) := by
    unfold steps
    linarith only [a,Nat.ceil_lt_add_one (zero_le_one.trans a)]
  have b : 5 ≤ log (n:ℝ)^10 := (by linarith only [hn.long] : 5 ≤ log (n:ℝ)).trans
    (le_self_pow₀ (by linarith only [hn.long]) (by decide : (10:ℕ) ≠ 0))
  have c := hn.power (x:=1001/1000000+1/1000) (y:=21/10000) (by norm_num)
  rw [rpow_add np] at c
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right b (by positivity)).trans c)
  unfold rad R at *
  linarith only [mul_le_mul_of_nonneg_right hi rp,mul_le_mul_of_nonneg_right a rp]

def Rare (S : Finset (A n)) :=
  volume S ((n:ℝ)^(16549/10000:ℝ)) < (steps n:ℝ)

theorem flat (hn : Room n) (small : Rare S) :
    ∃ r, R n ≤ r ∧ r ≤ cap n ∧ (ball S (r + 2*R n)).card ≤ 3*(ball S r).card := by
  have np := hn.pos
  have rp : 0 ≤ R n := by unfold R; positivity
  let f (i : ℕ) := volume S (rad n i)
  have upper : f (steps n) < (steps n:ℝ) :=
    (volume_le (ball_mono ((radius_bound hn).trans
      (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))))).trans_lt small
  have low : 0 ≤ f 0 :=
    log_nonneg (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩))
  have e : ∃ i < steps n, f (i+1)-f i ≤ 1 := by
    by_contra! h
    have up := sum_le_sum (s:=range (steps n)) (fun i hi => (h i (mem_range.mp hi)).le)
    rw [sum_const,nsmul_eq_mul,mul_one,card_range,sum_range_sub] at up
    linarith only [up,low,upper]
  obtain ⟨i,hi,loss⟩ := e
  have sub : rad n i ≤ rad n (steps n) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) (by positivity))
  refine ⟨rad n i,le_add_of_nonneg_right (by positivity),sub.trans (radius_bound hn),?_⟩
  have eq : rad n i + 2*R n = rad n (i+1) := by simp [rad,add_assoc,add_mul]
  rw [eq]
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  rw [← log_le_log_iff (Vtlean.NonVN.card_pos _ _)
    (mul_pos (by norm_num) (Vtlean.NonVN.card_pos _ _)),log_mul (by norm_num)
      (Vtlean.NonVN.card_pos _ _).ne']
  change f (i+1) ≤ log 3 + f i
  linarith only [loss,log_three]

lemma many_ball (hn : Room n) (rich : log (n:ℝ)^(29/10:ℝ) ≤ volume S (R n))
    {r : ℝ} (hr : R n ≤ r) : n^10 ≤ (ball S r).card := by
  have k : 0 < K n := Nat.ceil_pos.mpr (by have := hn.plus; positivity)
  have h : 1 ≤ n^10 := Nat.one_le_pow _ _ (by have := hn.size; omega)
  exact (le_self_pow₀ h k.ne').trans ((input hn rich).trans (card_le_card (ball_mono hr)))

end Six.CycleFlat
end
