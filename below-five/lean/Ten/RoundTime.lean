import Mathlib.Tactic.Ring

/-!
# Rounding the powers in the ordinary climb

Round the current time up to a multiple of m, take one step from
m to m+1, and repeat. A single additive allowance m(m+1) pays for
all the roundings. The bound below uses only natural numbers.
-/

namespace Ten.Climb

def blocks (m k : ℕ) := k / m + 1

def nextTime (m k : ℕ) := blocks m k * (m + 1)

def time (m k : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => nextTime m (time m k i)

theorem round_up {m : ℕ} (hm : 0 < m) (k : ℕ) : k ≤ blocks m k * m := by
  rw [blocks,add_mul,one_mul,mul_comm (k/m)]
  have h := Nat.mod_add_div k m
  have e := Nat.mod_lt k hm
  omega

theorem round_down (m k : ℕ) : blocks m k * m ≤ k + m := by
  rw [blocks,add_mul,one_mul,mul_comm (k/m)]
  exact Nat.add_le_add_right (Nat.mul_div_le k m) m

theorem next_bound (m k : ℕ) :
    m * (nextTime m k + m*(m+1)) ≤ (m+1) * (k + m*(m+1)) := by
  calc
    _ = (m+1) * (blocks m k * m) + m*(m*(m+1)) := by rw [nextTime];ring
    _ ≤ (m+1) * (k+m) + m*(m*(m+1)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (round_down m k)) _
    _ = _ := by ring

theorem time_bound (m k i : ℕ) :
    m^i * (time m k i + m*(m+1)) ≤ (m+1)^i * (k + m*(m+1)) := by
  induction i with
  | zero => simp [time]
  | succ i ih =>
    rw [pow_succ,pow_succ,time,mul_assoc]
    refine (Nat.mul_le_mul_left _ (next_bound m _)).trans ?_
    rw [mul_left_comm,mul_comm ((m+1)^i),mul_assoc]
    exact Nat.mul_le_mul_left (m+1) ih

theorem time_pos {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    0 < time m k i := by
  induction i with
  | zero => exact hk
  | succ i ih =>
    rw [time,nextTime]
    exact lt_of_lt_of_le ih ((round_up hm _).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))

end Ten.Climb

#print axioms Ten.Climb.time_bound
