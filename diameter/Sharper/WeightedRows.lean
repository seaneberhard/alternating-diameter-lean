import WeightedCouple

/-!
The row construction of §4 for a weighted first factor. Its distribution
enters only through domination of the forward law and the coupled draws.
-/

noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN

namespace Diameter250.Faster.Independent.WeightedRows
open Opening (Maximal)
open IdentifyRow

variable {n p u : ℕ} {B C : Finset (A n)}

theorem make_rows {b : Law (A n)} {μ : Babai.Law B} {W : Law (A n)} {w : Babai.Law C}
    (agree : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f, W.ex (fun h => f h⁻¹) = W.ex f)
    (dom : ∀ h, (WeightedBase.forward b μ).mass h ≤ 4 * W.mass h)
    (hp : p ≤ u) (hu : u < n) {d e : ℝ}
    (prev : Maximal w p d) (curr : Maximal w (p+1) e) :
    WeightedBase.Rows b μ u p d e := by
  obtain ⟨f,hf,ne,he⟩ := curr.2
  rcases SplitEigen.split W w agree rev prev.1 f hf ne he (by omega) with h |
    ⟨row,nonzero,off,center,coord⟩
  · exact Or.inl h
  let x : Tuples n p → E n := fun z => WithLp.toLp 2 (row z)
  right
  refine ⟨E n, inferInstance, inferInstance, W, act, rot, x, ?_, ?_,
    PrefixVariance.poincare agree prev.1 (by omega) (fun _ _ => rfl), ?_⟩
  · intro z
    ext i
    let ev : E n →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin n => ℝ) i
    change ev (∑ h, W.mass h • rot h (x ((act h).symm z))) = ev ((1-e) • x z)
    rw [map_sum,map_smul]
    simp only [map_smul,smul_eq_mul]
    have h := coord z i
    rw [Law.ex_eq_sum_mass] at h
    exact h
  · obtain ⟨z,i,h⟩ := nonzero
    exact ⟨z,fun q => h (congrArg (fun y : E n => y i) q)⟩
  · intro z nz
    obtain ⟨J,left,right,same,kernel⟩ := WeightedCouple.couple (P:=Exceptional.underlying z) b μ
      (by rw [Exceptional.underlying_card]; exact hp) hu.le
    exact identify (T:=WeightedBase.trans b μ u) (x:=x) off center nz J _ W
      left right same kernel dom


end Diameter250.Faster.Independent.WeightedRows
end
