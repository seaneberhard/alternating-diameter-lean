import Six.PowerPrice
import LowClimb
import Improved.Standard

/-! Tuples to the identity return bound in the two walk tests of §17. -/
noncomputable section
open Real Diameter250 Diameter250.Faster.Independent GroupDiameter Equiv Filter
namespace Six.PowerPrice

structure Test {n : ℕ} (ν : Law (Perm (Fin n))) (x a : ℝ) : Prop where
  pd : PositiveDefinite ν
  low : 0.014 ≤ x
  high : x ≤ 0.24
  nonneg : 0 ≤ a
  initial : ∃ t m : ℕ, PastThreshold n t ∧
    (x - 0.0000000002) * log (n:ℝ) ≤ log (t:ℝ) ∧
    (m:ℝ) ≤ (n:ℝ)^(a + 0.0001) ∧ Mixes (ν^m) t

def Returns (n : ℕ) : Prop :=
  ∀ {ν : Law (Perm (Fin n))} {x a : ℝ}, Test ν x a →
    ∃ M : ℕ, 0 < M ∧ (n:ℝ) * log (n:ℝ) ≤ M ∧
      6 * (M:ℝ) ≤ (n:ℝ)^(a + price x + 0.0003) ∧
      (n.factorial:ℝ) * (ν^M).mass 1 ≤ 3

lemma identity_mass {n : ℕ} {ν : Law (Perm (Fin n))} {ε : ℝ}
    (h : UniformUpToSign ε ν) (he : ε ≤ 1) :
    (n.factorial:ℝ) * ν.mass 1 ≤ 3 := by
  have h1 := (le_abs_self _).trans ((h 1).trans he)
  have bias : |ν.ex sgn * sgn (1 : Perm (Fin n))| ≤ 1 := by
    rw [abs_mul, abs_sgn, mul_one]
    exact ν.abs_ex_le_const fun g => (abs_sgn g).le
  linarith only [h1,(le_abs_self _).trans bias]

theorem returns : ∀ᶠ n : ℕ in atTop, Returns n := by
  obtain ⟨r, hr, C, whole⟩ := third_to_whole_group
  filter_upwards [eventually_room,
    absorb (6 * (r:ℝ) * (2 + 10^14)) (by norm_num : (0:ℝ) < 0.0001),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with n hn small big
  intro ν x a test
  obtain ⟨t,m,past,hl,hm,mix⟩ := test.initial
  have ready : (1/1000:ℝ) * log (n:ℝ) ≤ log (t:ℝ) := by
    apply le_trans _ hl
    exact mul_le_mul_of_nonneg_right (by linarith only [test.low]) hn.plus.le
  obtain ⟨q,hq,step⟩ := LowClimb.climb hn past ready m
  have cost := power hn test.low test.high test.nonneg hm hl small hq
  have mix' : Mixes (ν^(q + pad n)) (n/3) := by
    rw [pow_add]
    exact (step _ test.pd mix).mul_right _
  have u := whole n (by have := hn.size; omega) (List.replicate r (ν^(q + pad n)))
    (by intro ξ hξ; rw [(List.mem_replicate.mp hξ).2]; exact mix') (by simp)
  rw [List.prod_replicate, ← pow_mul] at u
  have floor : (n:ℝ) * log (n:ℝ) ≤ (↑((q + pad n)*r):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_add_left _ q).trans
      (Nat.le_mul_of_pos_right _ hr)))
  exact ⟨_, Nat.cast_pos.mp ((mul_pos hn.pos hn.plus).trans_le floor), floor,
    cost, identity_mass u ((div_le_one hn.pos).mpr big)⟩

end Six.PowerPrice
