import Five
import PowerBase

/-!
One step of the coding argument. Draw an ordered pair with law p and
then independently decide whether to apply the word joining its endpoints.
-/
noncomputable section
open Vtlean.NonVN
namespace Diameter250.Faster.Independent.CodeStep

variable {Ω G : Type*} [Group G]

def ζ (p : Law (Ω × Ω)) (h : Ω → Ω → G) : Law G :=
  p.bind fun z => (unif Bool).map fun b => if b then h z.1 z.2 else 1

theorem ζ_ex (p : Law (Ω × Ω)) (h : Ω → Ω → G) (f : G → ℝ) :
    (ζ p h).ex f = p.ex (fun z => (f 1 + f (h z.1 z.2)) / 2) := by
  rw [ζ, Law.ex_bind]
  refine p.ex_congr fun z => ?_
  rw [Law.ex_map, ex_unif_bool]
  rfl

variable {p : Law (Ω × Ω)} {h : Ω → Ω → G}

theorem ζ_symm (hs : ∀ f : Ω × Ω → ℝ, p.ex (fun z => f z.swap) = p.ex f)
    (hinv : ∀ z w, h w z = (h z w)⁻¹) : PowerBase.Symm (ζ p h) := by
  intro f
  rw [ζ_ex, ζ_ex, inv_one]
  refine (p.ex_congr ?_).trans (hs (fun z => (f 1 + f (h z.1 z.2)) / 2))
  intro z
  change (f 1 + f (h z.1 z.2)⁻¹) / 2 = (f 1 + f (h z.2 z.1)) / 2
  rw [hinv z.1 z.2]

theorem ζ_support {s : Set G} (h1 : 1 ∈ s) (mem : ∀ z w, h z w ∈ s) :
    ∀ g ∈ (ζ p h).support, g ∈ s := by
  intro g hg
  obtain ⟨z, _, hz⟩ := Law.mem_support_bind.mp hg
  obtain ⟨b, _, rfl⟩ := Law.mem_support_map.mp hz
  cases b
  · exact h1
  · exact mem z.1 z.2

theorem ζ_ball {S : Finset G} {R : ℝ} (mem : ∀ z w, h z w ∈ ball S R) :
    (ζ p h).support ⊆ ball S R := by
  intro g hg
  exact ζ_support (p := p) (s := ↑(ball S R)) (one_ball S R) mem g hg


end Diameter250.Faster.Independent.CodeStep
end
