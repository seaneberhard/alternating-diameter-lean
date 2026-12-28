import Six.OrbitCount
import Six.OrbitLCM
import Six.OrbitPower

/-! The common tuple law used for the two involutions, paper.tex lines
608–615, 1055, 1179 and 3217–3224. -/

open Equiv Finset Real
open Six.OrbitCount Six.OrbitPath

namespace Six.OrbitLaw

variable {α V : Type*} [Fintype α] [Fintype V]

def Marginals (p : V → ℝ) (g : V → Perm α) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ j ≤ 2*s, ∀ x y : Fin j ↪ α,
    (1-δ) / ((Fintype.card α).descFactorial j : ℝ) ≤ event p (fun z => maps (g z) x y) ∧
    event p (fun z => maps (g z) x y) ≤ (1+δ) / ((Fintype.card α).descFactorial j : ℝ)

/-- The indices of the odd paths in the paper. Index zero is redundant. -/
def indices (s : ℕ) : Finset ℕ := Icc 1 ((s-1)/2)

theorem mem_indices {s i : ℕ} (hi : i ∈ indices s) : 2*i+1 ≤ s := by
  obtain ⟨_, _⟩ := mem_Icc.mp hi
  omega

theorem card_indices (s : ℕ) : (indices s).card ≤ s := by
  simp only [indices, Nat.card_Icc]
  omega

theorem order_of_paths {h v : Perm α} {s : ℕ} (hn : 8 ≤ Fintype.card α)
    (hs : 10 * log (Fintype.card α) ≤ s) (hh : h ^ 2 = 1)
    (paths : ∀ i ∈ indices s, ∃ y : Fin (2*i+1) ↪ α, IsPath h (v*h*v⁻¹) y) :
    Fintype.card α ^ 3 < orderOf (h * (v*h*v⁻¹)) := by
  classical
  apply OrbitLCM.cube_lt_of_odd_dvd hn hs (orderOf_pos _)
  intro j hj hjs
  obtain ⟨i,rfl⟩ := hj
  by_cases hi : i = 0
  · simp [hi]
  obtain ⟨y,hy⟩ := paths i (mem_Icc.mpr ⟨by omega, by omega⟩)
  exact hy.dvd_orderOf hh (OrbitPower.conjugate_involution h v hh)

end Six.OrbitLaw
