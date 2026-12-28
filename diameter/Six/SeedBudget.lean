import Six.Assembly

/-! Finite-time cost of starting the two walks, lines 2138, 2703, 3236–3241. -/
noncomputable section
open Real Filter Equiv GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.OnAlt
open TraceFinal CostWalk WalkState

variable {n k : ℕ} {z : Vector n k} {ord : Ordinary (A n)} {a u σ : ℝ}

def Vol (z : Vector n k) (ord : Ordinary (A n)) (u a : ℝ) : Prop :=
  (n:ℝ)^a ≤ log ((WalkStabiliser.ball (metric z ord) ((n:ℝ)^u)).card : ℝ)

def VolumeStop (z : Vector n k) (ord : Ordinary (A n)) : Prop :=
  Vol z ord 0.71072 0.0158 ∨ Vol z ord 1.302 0.04795

theorem budget (hn : Room n) (ha : 0.0158 ≤ a)
    (slack : a + 2*u + 0.000001 ≤ 2*σ) (i : Fin 4) {t : ℕ} (ht : (t:ℝ) ≤ (n:ℝ)^a) :
    ∃ j : ℕ, 11*(t:ℝ)*log (n:ℝ) ≤ (j:ℝ)*(1/896) ∧
      (j:ℝ) * (10 * ((n:ℝ)^u)^2) ≤ 0.04 * (((n:ℝ)^σ)^2 / BlockNext.d i) ∧
      ∀ R : ℝ, 0 < R → (j:ℝ) * (2*R*((n:ℝ)^u)^2) ≤ R * (((n:ℝ)^σ)^2 / BlockNext.d i) / 4 := by
  let j := ⌈9856 * (t:ℝ) * log (n:ℝ)⌉₊
  have hl : 1 ≤ log (n:ℝ) := by linarith only [hn.long]
  have ha1 : 1 ≤ (n:ℝ)^a := one_le_rpow hn.one.le (by linarith only [ha])
  have ht' := mul_le_mul_of_nonneg_right ht hn.plus.le
  have h1 := one_le_mul_of_one_le_of_one_le ha1 hl
  have hc : (j:ℝ) < 9856 * (t:ℝ) * log (n:ℝ) + 1 :=
    Nat.ceil_lt_add_one (by have := hn.plus; positivity)
  have hj : (j:ℝ) ≤ 10000 * (n:ℝ)^a * log (n:ℝ) := by linarith only [hc,h1,ht']
  have h9 : 10^9 ≤ log (n:ℝ) ^ 9 :=
    (show 10^9 ≤ log (n:ℝ) by linarith only [hn.long]).trans (le_self_pow₀ hl (by decide))
  have h10 : 10^9 * log (n:ℝ) ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ) = 9+1 from rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right h9 hn.plus.le
  have hbound : 32000 * (j:ℝ) * ((n:ℝ)^u)^2 ≤ ((n:ℝ)^σ)^2 := by
    calc
      _ ≤ 32000 * (10000 * (n:ℝ)^a * log (n:ℝ)) * ((n:ℝ)^u)^2 := by gcongr
      _ = (320000000 * log (n:ℝ)) * (n:ℝ)^(a+2*u) := by
        rw [rpow_add hn.pos, mul_comm 2 u, Real.rpow_mul hn.pos.le, Real.rpow_two]
        ring
      _ ≤ _ := by
        have hh : 320000000 * log (n:ℝ) ≤ log (n:ℝ)^10 := by linarith only [h10,hn.plus]
        rw [← Real.rpow_two ((n:ℝ)^σ), ← Real.rpow_mul hn.pos.le]
        exact (mul_le_mul_of_nonneg_right hh (rpow_pos_of_pos hn.pos _).le).trans
          (hn.power (by linarith only [slack]))
  have di : 0 < (BlockNext.d i:ℝ) := Nat.cast_pos.mpr (BlockNext.d_pos i)
  have du : (BlockNext.d i:ℝ) ≤ 128 := by exact_mod_cast BlockNext.d_le i
  have hpaid : 250 * (j:ℝ) * ((n:ℝ)^u)^2 ≤ ((n:ℝ)^σ)^2 / BlockNext.d i := by
    rw [le_div_iff₀ di]
    apply le_trans (mul_le_mul_of_nonneg_left du (by positivity))
    linarith only [hbound]
  refine ⟨j, ?_, ?_, ?_⟩
  · linarith only [show 9856 * (t:ℝ) * log (n:ℝ) ≤ (j:ℝ) from Nat.le_ceil _]
  · linarith only [hpaid]
  · intro R hr
    have hpos : 0 ≤ R * (j:ℝ) * ((n:ℝ)^u)^2 := by positivity
    linarith only [hpos,mul_le_mul_of_nonneg_left hpaid hr.le]

end Six.OnAlt
