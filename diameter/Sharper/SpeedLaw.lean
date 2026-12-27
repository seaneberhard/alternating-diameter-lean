import SpeedCases

/-! An actual relative law on pairs at a variable radius whenever
the diameter is larger than n^5. The walk is an ordinary lazy power. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.SpeedLaw
open PowerBase PowerBudget FlatScale WideRadius

variable {n : ℕ} {S : Finset (A n)}

theorem support {R : ℝ} (hr : 0 ≤ R) {ζ : Law (A n)} (supp : ζ.support ⊆ ball S (R)) (j : ℕ) :
    (walk ζ j).support ⊆ ball S ((j:ℝ)*R) := by
  classical
  induction j with
  | zero =>
    rw [walk]
    intro g hg
    have : g = 1 := by simpa using hg
    subst g
    exact one_ball _ _
  | succ j ih =>
    rw [walk,conv]
    intro g hg
    obtain ⟨a,ha,h⟩ := Law.mem_support_bind.mp hg
    obtain ⟨b,hb,rfl⟩ := Law.mem_support_map.mp h
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact mem_ball_mul (by positivity) (by positivity) (supp ha) (ih hb)

lemma rounds (hn : Room n) (hK : 1 ≤ K n x) :
    (T₀ (K n x) (log (n:ℝ)) : ℝ) ≤ (n:ℝ)^(8981/100000:ℝ) := by
  have l : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have h := fixed_cost hK le_rfl l
  have k : (K n x:ℝ) ≤ 2*(n:ℝ)^x := by
    have a := one_le_rpow hn.one.le (by norm_num [x] : 0 ≤ x)
    exact (Nat.ceil_lt_add_one (zero_le_one.trans a)).le.trans (by linarith only [a])
  have b : 24018*log (n:ℝ) ≤ log (n:ℝ)^10 := by
    refine le_trans ?_ (pow_le_pow_right₀ l (by decide : 2 ≤ 10))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn.long]) hn.plus.le
  apply le_trans _ (hn.power (x:=x) (y:=8981/100000) (by norm_num [x]))
  linarith only [h, Nat.cast_nonneg (α:=ℝ) (K n x),mul_le_mul_of_nonneg_right k hn.plus.le,
    mul_le_mul_of_nonneg_right b (rpow_pos_of_pos hn.pos x).le]

theorem pair : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {u : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ → (n:ℝ)^5 < diam S →
    u ≤ 2 → Babai.Reaches (ball S ((n:ℝ)^u)) (Tuples n 2) →
    Level S ((n:ℝ)^(u+8981/100000)) 2 := by
  have flat := FinerBalls.by_law
  unfold FlatScale.At at flat
  filter_upwards [eventually_room, eventually_ge_atTop (4:ℕ), flat] with n hn large ready
  intro S u gen bad top reach
  have hK : 20 ≤ K n x := by
    have many : 20 ≤ log (n:ℝ)^10 :=
      (show 20 ≤ log (n:ℝ) by linarith only [hn.long]).trans
        (le_self_pow₀ (by linarith only [hn.long]) (by decide))
    have h := many.trans (hn.spare.trans ((rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num [x] : 1/10^12 ≤ x)).trans (Nat.le_ceil _)))
    exact_mod_cast h
  have ht : (n:ℝ)^u ≤ (n:ℝ)^2 := by
    rw [← Real.rpow_ofNat (n:ℝ) 2]
    exact rpow_le_rpow_of_exponent_le hn.one.le top
  have no : ¬Flat S (K n x) := fun h => bad.not_ge (ready gen h)
  obtain ⟨τ,sτ,hτ,gap⟩ := SpeedPair.gap large hK ht reach no
  have h1 : 1 ≤ K n x := by omega
  have good := PowerPrice.pair_gap (ζ:=τ) gap
  have law := PowerDamp.mixes (by omega) (by omega) hτ hτ
    (pair_le_one h1) good (pair_mix h1 (by linarith only [hn.long] : 1 ≤ log (n:ℝ)))
  refine ⟨by omega, _, law.enlarge ?_⟩
  apply (support (rpow_pos_of_pos hn.pos u).le (PowerPrice.M_support sτ sτ) _).trans
  apply ball_mono
  rw [Real.rpow_add hn.pos, mul_comm ((n:ℝ)^u)]
  exact mul_le_mul_of_nonneg_right (rounds hn h1) (by positivity)

end Diameter250.Faster.Independent.SpeedLaw
end
