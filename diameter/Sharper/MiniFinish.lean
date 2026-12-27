import MiniMax
import CodeFinish

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.MiniFinish
open PowerBase

/-- Lemma 2.1 of Smaller balls. The short walk holds with probability at
least one half. The dominated law in the other branch need not be symmetric. -/
theorem coding_lazy {n : ℕ} {S : Finset (A n)} (hn : 4 ≤ n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (K : ℕ) (hK : 20 ≤ K) :
    (∃ τ : Law (A n), τ.support ⊆ ball S ((n:ℝ)^2) ∧ Symm τ ∧
      Gap τ (Tuples n 2) (1/(128*(K:ℝ))) ∧ 1/2 ≤ τ.mass 1) ∨
    (∃ ζ b : Law (A n), ζ.support ⊆ ball S ((n:ℝ)^2) ∧ Symm ζ ∧
      (∀ g, b.mass g ≤ 2 * (walk ζ K).mass g) ∧
      ∀ g, b.mass g ≤ Real.exp (-(K : ℝ) / 10)) := by
  rcases MiniMax.dichotomy_lazy S K with h | ⟨J,t,F,hz,hu,hd⟩
  · exact .inl h
  · exact .inr (CodeFinish.coding hn gen K hK F hz hu hd)

/-- The form used in Section 3. -/
theorem coding {n : ℕ} {S : Finset (A n)} (hn : 4 ≤ n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (K : ℕ) (hK : 20 ≤ K) :
    (∃ τ : Law (A n), τ.support ⊆ ball S ((n:ℝ)^2) ∧ Symm τ ∧
      Gap τ (Tuples n 2) (1/(128*(K:ℝ)))) ∨
    (∃ ζ b : Law (A n), ζ.support ⊆ ball S ((n:ℝ)^2) ∧ Symm ζ ∧
      (∀ g, b.mass g ≤ 2 * (walk ζ K).mass g) ∧
      ∀ g, b.mass g ≤ Real.exp (-(K : ℝ) / 10)) := by
  rcases coding_lazy hn gen K hK with ⟨τ,hs,hr,hg,_⟩ | h
  · exact .inl ⟨τ,hs,hr,hg⟩
  · exact .inr h

end Diameter250.Faster.Independent.MiniFinish
end
