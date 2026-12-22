import Reduction.ReadPlainAny
import Reduction.ReadPlainStep

/-! Proposition 3.1. Follow the same sequence of advances for every
coefficient C. The reserve ball is fixed. Both the pinning argument and
the high-level transport test use its nontrivial pointwise fixers. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain.AllLog
open Babai.Alt.Reading.Plain.Arbitrary (threshold threshold_one)

variable {n : ℕ} {S : Finset (Perms n)} {C R r : ℝ}

/-- Once a billion-letter law is available, test for small support in
the reserve ball just once. In the other case Proposition 3.2 supplies
transport at every level, including any shortened last jump. -/
theorem from_level (hn : Large n) (hc : 1 ≤ C) (fit : C ≤ log (n:ℝ)^3)
    (hr : 1 ≤ R)
    (rich : max ((10:ℝ)^60) (2*C+5) * log (n:ℝ)^2 ≤ volume S R)
    (rad : 2*(n:ℝ)*R ≤ r) (base : Level S r 1000000000) :
    Level S ((n:ℝ)^(1000000000*(C+3)) * r) ⌈C*log (n:ℝ)⌉₊ := by
  have top : ⌈C*log (n:ℝ)⌉₊ ≤ start n := by
    apply Nat.ceil_mono
    exact (mul_le_mul_of_nonneg_right fit hn.plus.le).trans_eq (by ring)
  have small : 2*R ≤ r := (mul_le_mul_of_nonneg_right
    (by linarith only [hn.one] : (2:ℝ) ≤ 2*n) (zero_le_one.trans hr)).trans rad
  have active : 1 ≤ r := by linarith only [small,hr]
  by_cases far : ∀ g ∈ ball S (2*R), g ≠ 1 → n < 4*(moved g).card
  · exact Plain.LogRun.log_law hn hc fit active base
      (Plain.LogRun.transport_step hn hc top hr rich far rad)
  push Not at far
  obtain ⟨w,hw,hne,low⟩ := far
  have p := zero_le_one.trans active
  have finish := Plain.small_level hn.size p (base.restrict (by decide : 3 ≤ 1000000000))
    (ball_mono small hw) hne low (hn.room top)
  rw [← Real.rpow_natCast] at finish
  exact finish.radius (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn.one.le (by push_cast; linarith only [hc])) p)

/-- The exponent pays for the whole iteration and the initial orbit walk.
No change of alphabet is made, even on an induced orbit. -/
theorem opening (hn : Large n) (hc : 1 ≤ C) (fit : C ≤ log (n:ℝ)^3)
    (gen : ∀ x y : Tuples n 1000000000, ∃ g ∈ Subgroup.closure (S : Set (Perms n)), g • x = y)
    (hr : 1 ≤ R) (rich : max ((10:ℝ)^60) (2*C+5) * log (n:ℝ)^2 ≤ volume S R) :
    Level S ((n:ℝ)^(1000000000*(C+3)+1000000011)*R) ⌈C*log (n:ℝ)⌉₊ := by
  have room : 1000000002 ≤ n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_ofNat]
    linarith only [hn.log,log_le_sub_one_of_pos hn.pos]
  have base : Level S ((n:ℝ)^(1000000011:ℕ)*R) 1000000000 := by
    refine ⟨room,initial_billion_mixed (by omega) ?_ hr⟩
    intro x y
    obtain ⟨g,hg,hxy⟩ := gen x y
    exact ⟨g,hg,fun i => congrArg (fun z : Tuples n 1000000000 => z i) hxy⟩
  have h := from_level hn hc fit hr rich (initial_billion_cost room hr) base
  rw [←mul_assoc,←Real.rpow_natCast (n:ℝ) 1000000011,←Real.rpow_add hn.pos,
    Nat.cast_ofNat] at h
  exact h

/-- The coefficient needed in §5 is a direct specialization of the
arbitrary-C argument, with exactly the existing volume and radius bounds. -/
theorem first_transitive (hn : Large n)
    (gen : ∀ x y : Tuples n 1000000000, ∃ g ∈ Subgroup.closure (S : Set (Perms n)), g • x = y)
    (hr : 1 ≤ R) (rich : 10^60 * log (n:ℝ)^2 ≤ volume S R) :
    Level S ((n:ℝ)^(10^37:ℝ)*R) (Boot.first n) := by
  have fit : (10:ℝ)^26 ≤ log (n:ℝ)^3 :=
    (by norm_num : (10:ℝ)^26 ≤ (10^20)^3).trans
      (pow_le_pow_left₀ (by norm_num) hn.log 3)
  have price : max ((10:ℝ)^60) (2*10^26+5) = 10^60 :=
    max_eq_left (by norm_num)
  have h := opening hn (by norm_num) fit gen hr (by rw [price]; exact rich)
  exact h.radius (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)) (zero_le_one.trans hr))

/-- Proposition 3.1 with its original quantifiers. One volume threshold
for C both excludes the small degrees and pays for every step. -/
theorem proposition_3_1 (hc : 1 ≤ C) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ (n : ℕ) (S : Finset (Perms n)) (R : ℝ),
      1000000000 ≤ n →
      (∀ x y : Tuples n 1000000000,
        ∃ g ∈ Subgroup.closure (S : Set (Perms n)), g • x = y) →
      1 ≤ R → A₀ * log (n:ℝ)^2 ≤ volume S R →
      ⌈C*log (n:ℝ)⌉₊ + 2 ≤ n ∧
        ∃ μ : Law (ball S ((n:ℝ)^(1000000000*(C+3)+1000000011)*R)),
          MixedCheap.pointwise μ ⌈C*log (n:ℝ)⌉₊ := by
  refine ⟨threshold C,threshold_one hc,?_⟩
  intro n S R lo gen hr big
  obtain ⟨hn,hC⟩ := Plain.Arbitrary.size_of_volume lo hc big
  have fit := hC.trans (le_self_pow₀ (hc.trans hC) (by decide : (3:ℕ) ≠ 0))
  have budget : max ((10:ℝ)^60) (2*C+5) ≤ threshold C := by
    unfold threshold
    apply max_le <;> linarith only [hc,exp_pos (10^20+C)]
  obtain ⟨room,μ,mix⟩ := opening hn hc fit gen hr
    ((mul_le_mul_of_nonneg_right budget (sq_nonneg _)).trans big)
  exact ⟨room,μ,(MixedCheap.pointwise_iff μ _).mp mix⟩

#print axioms first_transitive
#print axioms proposition_3_1

end Babai.Alt.Reading.Plain.AllLog
end
