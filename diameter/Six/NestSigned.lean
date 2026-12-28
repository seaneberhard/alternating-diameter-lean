import Six.NestCodes
import Six.NestConvert

/-!
# Signed-walk input to the ordinary separation test

The hypotheses on collisions now concern unlabelled diagram lists and
deterministic encodings. The companion input concerns the candidates for
fresh fixed letters at the same powers. See paper.tex lines 917–977.
-/

noncomputable section
open Equiv Real Babai.Alt Vtlean.NonVN

namespace Six.NestSigned
open NestCodes NestPass NestSupply NestKernel NestTree

variable {n k : ℕ} {S : Finset (A n)} {r : ℝ} {a : A n}

def steps (n : ℕ) := ⌈20 * log (n:ℝ)⌉₊ - 1

structure Diagrams (a : A n) (k : ℕ) : Prop where
  single : ∀ j ≤ turns k, Count a.val (accuracy (log n) k) ((n:ℝ)^(-0.5:ℝ))
    (meeting (m := steps n) a.val j)
  pair : ∀ j ≤ turns k, Count a.val (accuracy (log n) k) ((n:ℝ)^(-0.5:ℝ))
    (fun u v : Signs (steps n) => fun g => (meeting a.val j u v g).offDiag)

def Candidates (a : A n) (k : ℕ) : Prop :=
  ∀ {B : Finset (A n)} (μ : Babai.Law B),
    μ.Mixes (Tuples n (accuracy (log n) k)) (n:ℝ)⁻¹ →
      ∃ Z, Fresh a.val μ (steps n) k Z

theorem signed (hn : Large n)
    (ht : Level S r (accuracy (log n) k)) (diag : Diagrams a k) (fresh : Candidates a k) :
    Experiment S r a k := by
  have np := hn.pos
  have lp := hn.plus
  obtain ⟨t,μ,hμ⟩ := ht
  have hu : precision n (accuracy (log n) k) ≤ (n:ℝ)⁻¹ := by
    have h : 0 < accuracy (log n) k := by unfold accuracy; positivity
    exact inv_anti₀ np (le_self_pow₀ hn.one.le (by omega))
  have mix := hμ.weaken hu
  obtain ⟨Z,hZ⟩ := fresh μ mix
  refine NestCodes.experiment μ t mix (by positivity) ?_ ?_ ?_ diag.single diag.pair hZ
  · rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)
  · have h : 100 ≤ (n:ℝ)^(0.32:ℝ) := by
      rw [rpow_def_of_pos np]
      exact le_trans (by linarith only [hn.L]) (add_one_le_exp _)
    exact (mul_le_mul_of_nonneg_right h (rpow_nonneg np.le _)).trans_eq
      (by rw [← rpow_add np]; congr 1; norm_num)
  · exact Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))

def Counts (n : ℕ) : Prop :=
  ∀ a : A n, (n:ℝ)^(0.519:ℝ) ≤ ((fixed a).card:ℝ) →
    ((fixed (a ^ 2)).card:ℝ) < (n:ℝ)^(0.804:ℝ) →
    ∀ k, start n ≤ k → k ≤ K n 0 → Diagrams a k ∧ Candidates a k

theorem needed (hn : Large n) (counts : Counts n) : Needed S r := by
  intro a _ hf hs R _ _ k hk hk' lev
  obtain ⟨diag,fresh⟩ := counts a hf hs k hk hk'
  exact signed hn lev diag fresh

theorem separation (h : Size n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (opening : Level S r (start n))
    (last : Last S ((n:ℝ)^(0.481:ℝ) * r)) (counts : Counts n)
    (ha : a ∈ ball S r) (hne : a ≠ 1) (hf : (n:ℝ)^(0.52:ℝ) ≤ ((fixed a).card:ℝ)) :
    diam S ≤ r * (n:ℝ)^(4.65:ℝ) :=
  NestConvert.separation h gen hr opening last (needed h.large counts) ha hne hf

end Six.NestSigned
#print axioms Six.NestSigned.separation
