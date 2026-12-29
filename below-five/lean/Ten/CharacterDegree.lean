import Ten.TypeLowest
import Mathlib.RepresentationTheory.Character

/-!
# The dimension of a nonzero joint component

On a space where the conjugacy averages act by scalars c, the trace
is the rank times c. The mean squared trace is at least one because
the identity is a nonzero intertwining map. This works over the reals.
-/

open Finset Module
noncomputable section
namespace Ten.Twist

variable {H V : Type*} [Group H] [Fintype H] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (ρ : Representation ℝ H V)
    {c : H → ℝ}

def ScalarAverages (c : H → ℝ) : Prop :=
  ∀ h, ∑ a, ρ (a*h*a⁻¹) = ((Fintype.card H : ℝ) * c h) • (1 : Module.End ℝ V)

theorem ScalarAverages.trace (hsc : ScalarAverages ρ c) (h : H) :
    ρ.character h = (finrank ℝ V : ℝ) * c h := by
  have e := congrArg (LinearMap.trace ℝ V) (hsc h)
  rw [map_sum,map_smul,LinearMap.trace_one,smul_eq_mul] at e
  change ∑ a, ρ.character (a*h*a⁻¹) = _ at e
  simp only [Representation.char_conj,sum_const,card_univ,nsmul_eq_mul] at e
  apply mul_left_cancel₀ (card_pos H).ne'
  exact e.trans (by ring)

variable [Nontrivial V]

theorem ScalarAverages.spherical (hsc : ScalarAverages ρ c)
    (realH : ∀ h : H, ∃ a, a * h * a⁻¹ = h⁻¹) : Spherical c := by
  have hk : (finrank ℝ V : ℝ) ≠ 0 := (Nat.cast_pos.mpr finrank_pos).ne'
  refine ⟨?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ hk
    rw [← trace ρ hsc,Representation.char_one,mul_one]
  · intro h
    obtain ⟨a,e⟩ := realH h
    apply mul_left_cancel₀ hk
    rw [← trace ρ hsc,← trace ρ hsc,← e,Representation.char_conj]
  · intro a h
    apply mul_left_cancel₀ hk
    rw [← trace ρ hsc,← trace ρ hsc,Representation.char_conj]
  · intro x y
    apply mul_left_cancel₀ hk
    rw [mul_sum]
    simp only [← trace ρ hsc]
    calc
      _ = LinearMap.trace ℝ V (ρ x * ∑ a, ρ (a*y*a⁻¹)) := by
        rw [mul_sum,map_sum]
        exact sum_congr rfl fun a _ => by
          rw [← map_mul,← mul_assoc,← mul_assoc]
          rfl
      _ = _ := by
        rw [hsc y,mul_smul_comm,mul_one,map_smul,smul_eq_mul]
        change _ * ρ.character x = _
        rw [trace ρ hsc]
        ring

theorem char_second :
    (Fintype.card H : ℝ) ≤ ∑ h, ρ.character h * ρ.character h⁻¹ := by
  have hn : (Nat.card H : ℝ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact (card_pos H).ne'
  let _ : Invertible (Nat.card H : ℝ) := invertibleOfNonzero hn
  have h := ρ.card_inv_mul_sum_char_mul_char_eq_finrank ρ
  have hI : Representation.IntertwiningMap.id ρ ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact fun e => hv (congrArg (fun f : ρ.IntertwiningMap ρ => f v) e)
  let _ : Nontrivial (ρ.IntertwiningMap ρ) := ⟨_,_,hI⟩
  have h1 : (1:ℝ) ≤ (finrank ℝ (ρ.IntertwiningMap ρ) : ℝ) := by
    exact_mod_cast (show 1 ≤ finrank ℝ (ρ.IntertwiningMap ρ) from finrank_pos)
  rw [← h,Nat.card_eq_fintype_card] at h1
  exact (one_le_inv_mul₀ (card_pos H)).mp h1

theorem ScalarAverages.lower (hsc : ScalarAverages ρ c) (hc : Spherical c) :
    degree c ≤ (finrank ℝ V : ℝ) := by
  have h := char_second ρ
  simp only [trace ρ hsc,hc.inv,← sq,mul_pow,← mul_sum] at h
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ hc.pos
  rw [hc.degree_sq]
  exact h

end Ten.Twist

#print axioms Ten.Twist.ScalarAverages.lower
#print axioms Ten.Twist.ScalarAverages.spherical
