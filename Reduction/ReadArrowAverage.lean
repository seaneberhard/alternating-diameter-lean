import Reduction.ReadArrowConditional
import Reduction.ReadArrowMass
import Reduction.DirectJoint
import Reduction.ReadRandomPrice

/-! Proposition 10.1. At fixed auxiliary permutations, test the precise
joint event by summing the disjoint fibres of the inverse prefix. Then
average the reciprocal size of the record fibre. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Arrow
open Classical Direct

variable {n k i j q : ℕ} {S C : Finset (A n)} {r : ℝ} {ν : Law C}
  {u : Tuples n q → ℝ}

/-- This summation retains the exact event probability even for empty
cells. No division by the probability of a prescribed prefix is needed. -/
theorem sum_prefix (ν : Law C) (P : Tuples n (i+j)) (F : Finset (Fin n))
    (t : A n × A n) (g : A n → ℝ) (a : ℝ)
    (cells : ∀ R : Tuples n (i+j),
      ν.mean (fun v => bit (v • R = P) * g v) ≤ ν.prob (fun v => v • R = P) * a) :
    ν.mean (fun v => bit (jointEvent P F t v) * g v) ≤ ν.prob (jointEvent P F t) * a := by
  let L := univ.filter fun R : Tuples n (i+j) =>
    inside (cut i j R).1 (movedSet t.1 F) ∧ inside (cut i j R).2 (movedSet t.2 F)
  have part (v : A n) :
      bit (jointEvent P F t v) = ∑ R ∈ L, bit (v • R = P) := by
    have mem : v⁻¹ • P ∈ L ↔ jointEvent P F t v := by
      simp only [L, mem_filter, mem_univ, true_and]
      rfl
    have eq (R : Tuples n (i+j)) : (v • R = P) = (R = v⁻¹ • P) :=
      propext eq_inv_smul_iff.symm
    simp_rw [eq]
    by_cases h : jointEvent P F t v
    · rw [bit_yes h, sum_eq_single_of_mem _ (mem.mpr h) (fun _ _ ne => bit_no ne), bit_yes rfl]
    rw [bit_no h]
    symm
    apply sum_eq_zero
    intro R hR
    exact bit_no (fun e => h (mem.mp (e ▸ hR)))
  unfold Law.prob
  simp_rw [part, sum_mul]
  rw [ν.linear_sum L (fun R v => bit (v • R = P) * g v),
    ν.linear_sum L (fun R v => bit (v • R = P)), sum_mul]
  exact sum_le_sum fun R _ => cells R

/-- Proposition 10.1, lines 1392–1396, including the tensor error after the uniform calculation. -/
theorem transfer_price (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hq : q = k/25) (lev : Level S r k) :
    4 * (exp (-(volume S r / 2)) + (n:ℝ)^(-(9/1000:ℝ)*q)) +
      (n:ℝ)^((q:ℝ) - (k:ℝ)/8) ≤ (n:ℝ)^(-((q:ℝ)/125)) := by
  have hn : 1 ≤ n := by have := lev.1; omega
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have pos := zero_lt_one.trans_le one
  have qpos : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr (by omega)
  have qk : 25*(q:ℝ) ≤ k := by exact_mod_cast (by omega : 25*q ≤ k)
  have nine : 9 ≤ (n:ℝ)^(1/1000000:ℝ) :=
    le_trans (by exact_mod_cast (show 9 ≤ k by omega)) small
  let R := (n:ℝ)^(-(9/1000:ℝ)*q)
  have diag : exp (-(volume S r / 2)) ≤ R := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) (reciprocal_price hn hq lev)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_neg pos.le]
    apply Real.rpow_le_rpow_of_exponent_le one
    push_cast
    linarith only [qpos]
  have err : (n:ℝ)^((q:ℝ) - (k:ℝ)/8) ≤ R :=
    Real.rpow_le_rpow_of_exponent_le one (by linarith only [qk,qpos])
  refine le_trans (b := 9 * R) (by unfold R at diag err ⊢; linarith only [diag,err]) ?_
  refine (mul_le_mul_of_nonneg_right nine (by unfold R; positivity)).trans ?_
  unfold R
  rw [← Real.rpow_add pos]
  exact Real.rpow_le_rpow_of_exponent_le one (by linarith only [qpos])

/-- Equation (10.4) summed over each fixed pair's compatible prefixes and
averaged over the conditional record distribution. -/
theorem base_sharp (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hp : i+j ≤ k) (hq : q = k/25) (P : Tuples n (i+j)) (F : Finset (Fin n))
    (t : A n × A n) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (sep : Separated S (36*r)) (hr : 0 ≤ r)
    {T : Type} {R : Finset T} (ρ : Law R) (J : T → Finset (A n))
    (sub : ∀ z ∈ R, J z ⊆ ball S r) (hj : ∀ z, (J z).Nonempty)
    (recip : ρ.mean (fun z => ((J z).card:ℝ)⁻¹) ≤ exp (-(volume S r/2))) :
    ρ.mean (fun z => ν.mean (fun v =>
      bit (jointEvent P F t v) * energy (gram (Law.uniform (hj z)) (shifted u v)))) ≤
      4 * ((F.card:ℝ)/n)^(i+j) * (exp (-(volume S r/2)) + (n:ℝ)^(-(9/1000:ℝ)*q)) := by
  have one (z : T) (hz : z ∈ R) :
      ν.mean (fun v => bit (jointEvent P F t v) *
        energy (gram (Law.uniform (hj z)) (shifted u v))) ≤
        ν.prob (jointEvent P F t) * (((J z).card:ℝ)⁻¹ + (n:ℝ)^(-(9/1000:ℝ)*q)) := by
    exact sum_prefix ν P F t (fun v => energy (gram (Law.uniform (hj z)) (shifted u v))) _
      (fun Q => conditional exacts big hk small hp hq P Q hu norm off sep hr (sub z hz) (hj z))
  refine (ρ.mono one).trans ?_
  rw [ρ.scale, ρ.mean_add, ρ.const]
  refine (mul_le_mul_of_nonneg_left (add_le_add recip le_rfl) (ν.prob_nonneg (jointEvent P F t))).trans ?_
  exact mul_le_mul_of_nonneg_right (joint_mass exacts big hk small hp F P t) (by positivity)

/-- Per-pair bound including the probability of simultaneous prefix success. -/
theorem base (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (hk : 200 ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ))
    (hp : i+j ≤ k) (hq : q = k/25) (P : Tuples n (i+j)) (F : Finset (Fin n))
    (t : A n × A n) (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (sep : Separated S (36*r)) (hr : 0 ≤ r) (lev : Level S r k)
    {T : Type} {R : Finset T} (ρ : Law R) (J : T → Finset (A n))
    (sub : ∀ z ∈ R, J z ⊆ ball S r) (hj : ∀ z, (J z).Nonempty)
    (recip : ρ.mean (fun z => ((J z).card:ℝ)⁻¹) ≤ exp (-(volume S r/2))) :
    ρ.mean (fun z => ν.mean (fun v =>
      bit (jointEvent P F t v) * energy (gram (Law.uniform (hj z)) (shifted u v)))) ≤
      ((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-((q:ℝ)/125)) := by
  refine (base_sharp exacts big hk small hp hq P F t hu norm off sep hr ρ J sub hj recip).trans ?_
  rw [mul_comm (4:ℝ) _, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ (n:ℝ)^((q:ℝ)-(k:ℝ)/8))).trans
    (transfer_price hk small hq lev)


end Babai.Alt.Reading.Arrow
end

