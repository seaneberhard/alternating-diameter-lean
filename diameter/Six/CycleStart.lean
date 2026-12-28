import Improved.Scale
import Six.CycleList
import Six.CycleInterval

/-!
# Preparing the original and filtered powers

Paper, lines 54–76 and 3244. Separation with exponent .804 is used only
on the original powers. On differences the admissible exponent is .808.
-/

noncomputable section
open Real Vtlean.NonVN Babai Babai.Alt Finset Equiv Diameter250
open Six.CycleList Six.CycleInterval
namespace Six.CycleStart

variable {n b a m : ℕ} {S : Finset (A n)} {u : A n} {r R ρ : ℝ}

def cutoff (n : ℕ) (ρ : ℝ) := ⌊(n : ℝ) ^ ρ⌋₊

theorem small (hn : Room n) (hρ : ρ ≤ 808 / 1000) :
    5 * cutoff n ρ ≤ n := by
  have p : 5 ≤ log (n : ℝ) ^ 10 :=
    (by linarith only [hn.long] : 5 ≤ log (n : ℝ)).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide : (10 : ℕ) ≠ 0))
  have h := hn.power (x := ρ) (y := 1) (by linarith only [hρ])
  rw [Real.rpow_one] at h
  have hc : (cutoff n ρ : ℝ) ≤ (n : ℝ) ^ ρ :=
    Nat.floor_le (Real.rpow_pos_of_pos hn.pos ρ).le
  exact_mod_cast (mul_le_mul p hc (Nat.cast_nonneg _) (by positivity)).trans h

theorem tight_at (sep : ∀ g ∈ ball S r, g ≠ 1 → ((fixed g).card : ℝ) < (n:ℝ)^ρ) :
    TightAt S r (cutoff n ρ) :=
  fun g hg hne => Nat.le_floor (sep g hg hne).le

structure Prepared (S : Finset (A n)) (u : A n) (r ρ : ℝ) (a b m : ℕ) : Prop where
  setup : Setup S u r b (steps n) (threshold n) (cutoff n ρ)
  index_pos : 0 < a
  index_le : a ≤ n
  witness : (fixed (u ^ a)).card = m
  fixed_le : ∀ i : ℕ, 0 < i → i ≤ n → (fixed (u ^ i)).card ≤ m
  lower : n ≤ m ^ 2
  limit : (m : ℝ) ≤ (n : ℝ) ^ (804 / 1000 : ℝ)
  pos : 0 < b
  top : b ≤ n
  cost : b * n ≤ 2 * m ^ 2
  length : (b : ℝ) * window n m ≤ (n : ℝ) ^ (805 / 1000 : ℝ)
  classes : ∀ d : ℕ, 0 < d → d ≤ n / b → (colour (u ^ b) d).card ≤ m
  good : 9 * n ≤ 10 * (univ.filter fun x => window n m < period (u ^ b) x ∧
    period (u ^ b) x ≤ n / b).card

lemma fixedLetters_eq (u : A n) (i : ℕ) :
    CycleFilter.fixedLetters (u.val ^ i) = fixed (u ^ i) := by
  ext x
  simp only [CycleFilter.fixedLetters, mem_filter, mem_univ, true_and, mem_fixed, Subgroup.coe_pow]

/-- The short powers, the maximizing index and the filtered permutation are
constructed together. No bound on fixed points of powers above n occurs. -/
theorem prepare (hn : Room n) (hρ : ρ ≤ 808 / 1000)
    (hr : 0 ≤ r) (pw : ∀ i : ℕ, 0 < i → i ≤ n → u ^ i ∈ ball S r)
    (hfix : ∀ i : ℕ, 0 < i → i ≤ n → ((fixed (u ^ i)).card : ℝ) ≤
      (n : ℝ) ^ (804 / 1000 : ℝ)) :
    ∃ a b m : ℕ, Prepared S u r ρ a b m := by
  have no : 1 ≤ n := by have := hn.size; omega
  obtain ⟨a,m,b,hap,han,hmax,hf,hl,hu,hb,ht,hcost,hwin,hmark,hcl,hgood⟩ :=
    interval90 u.val (Fintype.card_fin n) no hn.long
      (by simpa only [fixedLetters_eq] using hfix)
  rw [fixedLetters_eq] at hmax
  refine ⟨a,b,m,⟨no,hr,(step_cap (Nat.one_le_cast.mpr no) (by linarith only [hn.long])).le,
    CycleRootThreshold.gap no hρ,pw,?_⟩,hap,han,hmax,?_,hl,hu,hb,ht,hcost,hwin,hcl,hgood⟩
  · simpa only [Subgroup.coe_pow] using hmark
  intro i hip hin
  rw [← fixedLetters_eq]
  exact hf _ hip (by simpa using hin)

theorem prepare_of_order (hn : Room n) (hρ : ρ ≤ 808 / 1000)
    (hR : 0 ≤ R) (hr : (n:ℝ) * R ≤ r) (hu : u ∈ ball S R)
    (ho : n ^ 3 < orderOf u)
    (sep : ∀ g ∈ ball S r, g ≠ 1 → ((fixed g).card:ℝ) < (n:ℝ)^(804/1000:ℝ)) :
    ∃ a b m : ℕ, Prepared S u r ρ a b m := by
  have pw (i : ℕ) (_ : 0 < i) (hin : i ≤ n) : u ^ i ∈ ball S r :=
    ball_mono ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hin) hR).trans hr)
      (mem_ball_pow hR hu)
  refine prepare hn hρ ((by positivity : 0 ≤ (n:ℝ) * R).trans hr) pw ?_
  intro i hip hin
  refine (sep _ (pw _ hip hin) ?_).le
  intro he
  exact ho.not_ge ((Nat.le_of_dvd hip (orderOf_dvd_of_pow_eq_one he)).trans
    (hin.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n)))

end Six.CycleStart
end
