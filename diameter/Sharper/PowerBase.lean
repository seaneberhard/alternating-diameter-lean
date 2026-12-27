import LazyDefect

/-! Shared notation for the single short walk in Sections 2 and 3. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.PowerBase
open BuildWalk

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

def conv (μ ν : Law G) : Law G :=
  μ.bind fun g => ν.map fun h => g * h

def walk (μ : Law G) : ℕ → Law G
  | 0 => Law.pure 1
  | j+1 => conv μ (walk μ j)

def Symm (μ : Law G) : Prop :=
  ∀ f : G → ℝ, μ.ex (fun g => f g⁻¹) = μ.ex f

def D (μ : Law G) (f : X → ℝ) : ℝ :=
  Babai.energy f - μ.ex (corr f f)

def Gap (μ : Law G) (X : Type*) [Fintype X] [MulAction G X] (d : ℝ) : Prop :=
  ∀ f : X → ℝ, (∑ x, f x) = 0 → d * Babai.energy f ≤ D μ f

def M (ζ τ : Law G) : Law G := half (Law.pure 1) (half ζ τ)
def W₀ (b V : Law G) : Law G := step (half b V)
def W₁ (b V : Law G) : Law G := step (conv b V)

theorem conv_ex (μ ν : Law G) (f : G → ℝ) :
    (conv μ ν).ex f = μ.ex (fun g => ν.ex (fun h => f (g * h))) := by
  simp only [conv, Law.ex_bind, Law.ex_map]

theorem displacement (μ : Law G) (f : X → ℝ) :
    (μ.ex fun h => ∑ x, (f (h • x) - f x)^2) = 2 * D μ f :=
  LazyDefect.displacement μ f

theorem D_nonneg (μ : Law G) (f : X → ℝ) : 0 ≤ D μ f := by
  have h : 0 ≤ μ.ex (fun h => ∑ x, (f (h • x) - f x)^2) :=
    μ.ex_nonneg _ fun _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [displacement] at h
  linarith

end Diameter250.Faster.Independent.PowerBase
