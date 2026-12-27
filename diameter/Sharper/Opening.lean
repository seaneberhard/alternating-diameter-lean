import JointWords
import TupleSpectrum
import BuildWalk

/-! Word radius, existence of extremal eigenvectors and two local conversions. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.Opening
open JointWords BallSizes

variable {n k : ℕ} {S B : Finset (A n)} {r H : ℝ}

theorem support {μ : Babai.Law (ball S r)} (hr : 0 ≤ r) :
    (forward S μ).support ⊆ ball S (radius n + r) := by
  classical
  intro g hg
  obtain ⟨v,hv,hprod⟩ := Law.mem_support_bind.mp hg
  obtain ⟨b,hb,rfl⟩ := Law.mem_support_map.mp hprod
  have hb' := (Finset.ext_iff.mp (support_unifOn (ball S (radius n)) ⟨1,one_ball _ _⟩) b).mp hb
  refine mem_ball_mul (by unfold radius; positivity) hr hb' ?_
  by_contra he
  apply Law.mem_support.mp hv
  have h := Law.mass_ofFinset (ball S r) μ.weight (fun v _ => μ.weight_nonneg v) μ.sum_weight v
  exact h.trans (if_neg he)

def Maximal (w : Babai.Law B) (k : ℕ) (d : ℝ) : Prop :=
  (∀ f : Tuples n k → ℝ, Babai.centered f →
    Babai.pairing f (w.act f) ≤ (1-d)*Babai.energy f) ∧
  ∃ f : Tuples n k → ℝ, Babai.centered f ∧ f ≠ 0 ∧ w.act f = (1-d) • f

theorem spectrum {w : Babai.Law B} {W : Law (A n)}
    (same : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f, W.ex (fun h => f h⁻¹) = W.ex f) :
    ∃ gap : ℕ → ℝ, ∀ k, 1 ≤ k → k < n → Maximal w k (gap k) := by
  have each : ∀ k : ℕ, ∃ d : ℝ, 1 ≤ k → k < n → Maximal w k d := by
    intro p
    by_cases good : 1 ≤ p ∧ p < n
    · have size : 2 ≤ Fintype.card (Tuples n p) := by
        rw [tuple_card]
        apply le_trans _ (Nat.pow_sub_le_descFactorial n p)
        exact (show 2 ≤ n+1-p by omega).trans (Nat.le_self_pow (by omega : p ≠ 0) _)
      obtain ⟨d,h⟩ := TupleSpectrum.exists_gap (BuildWalk.adjoint same rev p) size
      exact ⟨d, fun _ _ => h⟩
    · exact ⟨0,fun lo hi => (good ⟨lo,hi⟩).elim⟩
  exact Classical.axiomOfChoice each

/-- One application charges H once and only needs volume at the indicated radius. -/
theorem slow_level (hn : Room n) (hk : k+2 ≤ n) (hr : 0 < r) (hH : 0 ≤ H)
    (cap : volume S ((2*H+2)*r) ≤ H)
    (arrive : Babai.Reaches (ball S r) (Tuples n k)) :
    Level S ((repetitions n k:ℝ)*((2*H+2)*r)) k := by
  obtain ⟨μ,hμ⟩ := @Babai.local_mix (A n) _ (Tuples n k) _ S r _ H _ (transitive hk)
    hH hr cap arrive (repetitions n k)
  exact ⟨hk,μ,hμ.weaken (enough_steps (by have := hn.size;omega))⟩

theorem slow_twice (hn : Room n) (hk : k+2 ≤ n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hH : 0 ≤ H)
    (first : volume S ((2*H+2)*(n:ℝ)^2) ≤ H) (hr : 0 < r)
    (second : volume S ((2*H+2)*r) ≤ H)
    (pins : Level S ((repetitions n 2:ℝ)*((2*H+2)*(n:ℝ)^2)) 2 →
      Babai.Reaches (ball S r) (Tuples n k)) :
    Level S ((repetitions n k:ℝ)*((2*H+2)*r)) k :=
  slow_level hn hk hr hH second (pins
    (slow_level hn (by have := hn.size; omega) (by have := hn.pos; positivity) hH first
      (fixed_transport gen 2)))

end Diameter250.Faster.Independent.Opening
end
