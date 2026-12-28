import Six.ExitMixing
import Six.TraceRegular
import Faster.RealBound

/-! Passing between the regular walk on the alternating group and the
tuple law on all permutations. No loss of a factor of two at the identity. -/
noncomputable section
open Real Equiv GroupDiameter Babai.Alt
namespace Six.OnAlt
open PowerPrice TraceRegular
variable {n : ℕ}

def extend (μ : Law (A n)) : Law (Perm (Fin n)) := μ.map Subtype.val

theorem extend_pow (μ : Law (A n)) (k : ℕ) : extend μ ^ k = extend (μ ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, pow_succ, ih]; rfl

theorem return_eq (μ : Law (A n)) (M : ℕ) :
    (K μ.mass ^ M) 1 1 = (extend μ ^ M).mass 1 := by
  rw [extend_pow]
  have h : (extend (μ^M)).mass 1 = (μ^M).mass 1 :=
    Law.mass_map_of_injective (μ^M) Subtype.val_injective (1 : A n)
  rw [h]
  refine pow_apply_one _ (fun k g => (μ^k).mass g) ?_ ?_ M 1
  · intro x
    rw [pow_zero]
    change (Law.pure (1 : A n)).mass x = _
    rw [Law.mass_pure]
    split_ifs <;> first | rfl | grind
  · intro j x
    rw [pow_succ']
    change (μ.bind (fun y => (μ ^ j).map fun g => y * g)).mass x = _
    rw [Law.mass_bind, μ.ex_eq_sum_mass]
    refine Finset.sum_congr rfl fun y _ => congrArg (μ.mass y * ·) ?_
    rw [Law.mass_map, Law.mass]
    simp only [eq_inv_mul_iff_mul_eq]

lemma twice (hn : 2 ≤ n) :
    2 * (Fintype.card (A n) : ℝ) = n.factorial := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have h := two_mul_card_alternatingGroup (α := Fin n)
  rw [Fintype.card_perm, Fintype.card_fin] at h
  exact_mod_cast h

theorem small_return (hn : 2 ≤ n) (hr : Returns n)
    {μ : Law (A n)} {x a : ℝ} (test : Test (extend μ) x a) :
    ∃ M : ℕ, 0 < M ∧ (n:ℝ) * log (n:ℝ) ≤ M ∧
      6 * (M:ℝ) ≤ (n:ℝ)^(a + price x + 0.0003) ∧
      (Fintype.card (A n) : ℝ) * (K μ.mass ^ M) 1 1 ≤ 3/2 := by
  obtain ⟨M, pos, big, up, ret⟩ := hr test
  refine ⟨M,pos,big,up,?_⟩
  rw [return_eq]
  rw [← twice hn] at ret
  linarith only [ret]

end Six.OnAlt
