import Improved.Collision

/-!
# From log(n)^(23/20) tuples to the prescribed starting law

The radius cost is at most n^37, including the final amplification.
-/
noncomputable section
open Real Filter Babai.Alt GroupDiameter
namespace Diameter250.Shuffle
variable {n t b h k m s j v : ℕ}
open Equiv Vtlean.NonVN
variable {S : Finset (A n)} {r : ℝ}

lemma gate_large (hn : Room n) : 10000 ≤ gate n := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_ofNat]
  exact hn.L.trans ((rpow_one _).symm.le.trans
    ((rpow_le_rpow_of_exponent_le (by linarith only [hn.L])
      (by norm_num : (1:ℝ) ≤ 23/20)).trans (Nat.le_ceil _)))

lemma exhausted (d : Band n t) :
    log (log (t:ℝ)) < log (log (gate n:ℝ)) + 126/100 := by
  have hn := d.tall
  have gl : log (n:ℝ)^(23/20:ℝ) ≤ gate n := Nat.le_ceil _
  have p : 0 < log (gate n:ℝ) := log_pos
    (Nat.one_lt_cast.mpr (by have := gate_large hn.toRoom;omega))
  have a := log_le_log (rpow_pos_of_pos hn.plus _) gl
  have b := log_le_log d.roomy.pos d.upper
  rw [log_rpow hn.plus] at a
  rw [log_pow] at b
  push_cast at b
  rw [log_lt_iff_lt_exp d.roomy.plus,exp_add,exp_log p]
  have c : 7/2 < exp (126/100:ℝ) := by
    rw [← Real.log_lt_iff_lt_exp (by norm_num)]
    have q : (7:ℝ)/2 < (101/100:ℝ)^126 := by norm_num
    have e := log_lt_log (by norm_num) q
    rw [log_pow] at e
    push_cast at e
    linarith only [e,Real.log_le_sub_one_of_pos (by norm_num : 0 < (101/100:ℝ))]
  linarith only [a,b,mul_lt_mul_of_pos_left c p,p]

def Arrived (S : Finset (A n)) (r : ℝ) :=
  ∃ μ : Babai.Law (ball S r), collisions (start n) (liftLaw μ) ≤ 1 + 1/2

lemma Arrived.mono (h : Arrived S r) {s : ℝ} (hs : r ≤ s) : Arrived S s := by
  obtain ⟨μ,hμ⟩ := h
  exact ⟨μ.enlarge (ball_mono hs),hμ⟩

lemma rounds (hn : Tall n) (hr : 0 ≤ r) (h : Level S r (gate n))
    (below : gate n < start n) (k : ℕ) :
    Arrived S ((2:ℝ)^k*r) ∨
    ∃ t, Band n t ∧ log (log (gate n:ℝ)) + k/(42*log (n:ℝ)) ≤ log (log (t:ℝ)) ∧
      ∃ μ : Babai.Law (ball S ((2:ℝ)^k*r)), Mixes (liftLaw μ) t := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    obtain ⟨ht,μ,hμ⟩ := h
    exact .inr ⟨gate n,⟨hn,le_rfl,below⟩,by simp,μ,liftLaw_mixes (by omega)
      (precision_lt (by have := gate_large hn.toRoom;omega) (by have := hn.size;omega)).le hμ⟩
  | succ k ih =>
    rw [pow_succ',mul_assoc,two_mul]
    have p : 0 ≤ (2:ℝ)^k*r := by positivity
    rcases ih with done|⟨t,d,low,μ,mixes⟩
    · exact .inl (done.mono (le_add_of_nonneg_right p))
    obtain ⟨b,h,k',m,s,j,plan⟩ := layout d
    obtain ⟨v,go⟩ := plan.advance
    obtain ⟨mix,good⟩ := double plan go mixes mixes
    by_cases top : start n ≤ v
    · left
      refine ⟨twice p μ,?_⟩
      rw [lift_twice]
      have c := (collisions_mono top mix.le (μ:=liftLaw μ * liftLaw μ)).trans good
      exact c.trans (add_le_add le_rfl ((div_le_iff₀ d.roomy.pos).mpr
        (by linarith only [d.roomy.huge])))
    refine .inr ⟨v,⟨hn,d.above.trans go.up.le,lt_of_not_ge top⟩,?_,twice p μ,?_⟩
    · rw [Nat.cast_succ,add_div,←add_assoc]
      exact (add_le_add_left low _).trans go.progress
    · rwa [lift_twice]

lemma rounds_price (hn : Room n) :
    (n:ℝ)^(1/100:ℝ) * 2^⌈53*log (n:ℝ)⌉₊ ≤ (n:ℝ)^37 := by
  have np := hn.pos
  have lp := hn.plus
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 53 * log (n:ℝ))
  rw [←log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_rpow np,log_pow,log_pow]
  push_cast
  linarith only [hn.L,h,mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (Nat.cast_nonneg ⌈53*log (n:ℝ)⌉₊)]

theorem gate_to_start (hn : Tall n) (hr : 0 ≤ r) (h : Level S r (gate n)) :
    Level S ((n:ℝ)^37 * r) (start n) := by
  by_cases top : start n ≤ gate n
  · exact (h.restrict top).radius (le_mul_of_one_le_left hr (one_le_pow₀ hn.one.le))
  let k := ⌈53*log (n:ℝ)⌉₊
  rcases rounds hn hr h (lt_of_not_ge top) k with ⟨μ,ok⟩|⟨t,d,hg,-⟩
  · apply (amplify hn.toRoom (by have := hn.toLarge.spare;omega)
      (by have := hn.start_low;omega) hn.start_le (by positivity) μ ok).radius
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rounds_price hn.toRoom) hr
  have p := hn.plus
  have lo : 126/100 ≤ (k:ℝ)/(42*log (n:ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    unfold k
    linarith only [Nat.le_ceil (53*log (n:ℝ)),p]
  exact False.elim (by linarith only [exhausted d,hg,lo])

end Diameter250.Shuffle
