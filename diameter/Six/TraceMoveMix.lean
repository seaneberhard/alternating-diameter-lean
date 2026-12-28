import Six.Obstruction
import Reduction.Sections

/-!
Paper.tex, lines 2094–2098 and 3228. The law on selected short words
retains relative accuracy on triples. Its thirtieth power supplies the
precision required by the support argument.
-/

namespace Six.TraceMoveMix

open Babai Babai.Alt Vtlean.NonVN

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
  {B C T : Finset G} {ε δ : ℝ}

/-- Relative errors multiply under independent products. Shifting the first
average by a constant makes it a nonnegative test for the second law. -/
theorem product_mixes {μ : Babai.Law B} {ν : Babai.Law C}
    (hm : μ.Mixes X ε) (hn : ν.Mixes X δ)
    (len : ∀ g ∈ B, ∀ h ∈ C, g * h ∈ T) :
    (μ.product ν len).Mixes X (δ * ε) := by
  intro f hf x
  have : Nonempty X := ⟨x⟩
  let c := ε * Babai.unif f - Babai.unif f
  have hpos (y : X) : 0 ≤ μ.act f y + c := by
    change 0 ≤ μ.mean (fun g => f (g • y)) + (ε * Babai.unif f - Babai.unif f)
    linarith only [(abs_le.mp (hm f hf y)).1]
  have hu : Babai.unif (fun y => μ.act f y + c) = ε * Babai.unif f := by
    have he := unif_const (X := X) c
    unfold Babai.unif at he ⊢
    rw [Finset.sum_add_distrib, μ.act_sum, mul_add, he]
    unfold c Babai.unif
    ring
  have h := hn _ hpos x
  rw [hu, ν.mean_add (fun g => μ.act f (g • x)) (fun _ => c), ν.const] at h
  change |(μ.product ν len).act f x - Babai.unif f| ≤ _
  rw [Babai.Law.product_act, mul_assoc]
  have he : ν.mean (fun g => μ.act f (g • x)) + c - ε * Babai.unif f =
      ν.act (μ.act f) x - Babai.unif f := by
    unfold c Babai.Law.act
    ring
  rwa [he] at h



/-- A positive number of independent steps with support in the alphabet. -/
theorem iterate_mixes (μ : Babai.Law B) (hm : μ.Mixes X ε) (m : ℕ) :
    ∃ ν : Babai.Law (ball B ((m + 1 : ℕ) : ℝ)), ν.Mixes X (ε ^ (m + 1)) := by
  induction m with
  | zero =>
    rw [Nat.zero_add, Nat.cast_one, pow_one]
    exact ⟨_, hm.enlarge (subset_ball le_rfl)⟩
  | succ m ih =>
    obtain ⟨ν, hν⟩ := ih
    rw [pow_succ']
    refine ⟨_, product_mixes hν hm ?_⟩
    intro g hg h hh
    rw [Nat.cast_succ]
    exact mem_ball_mul (by positivity) (by norm_num) hg (subset_ball le_rfl hh)

theorem level_triples {n : ℕ} (hn : 5 ≤ n) {S : Finset (A n)} (μ : Babai.Law S)
    (hm : μ.Mixes (Tuples n 3) (1 / (n : ℝ))) : Level S 30 3 := by
  have h := iterate_mixes μ hm 29
  norm_num [one_div, inv_pow] at h
  exact ⟨hn, h⟩

end Six.TraceMoveMix
