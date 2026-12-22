import Reduction.AgreePhi

/-! Auxiliary notation for the varying agreement parameter. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Agreement
open Classical Tails Rates
variable {n m d h : ℕ} {S J B : Finset (A n)} {μ : Law B}
    {D : Fin n → Finset (Fin n)} {s w H a r ρ ξ θ G L : ℝ}

variable {σ : Equiv.Perm (Fin n)}

def matchesOn (σ : Equiv.Perm (Fin n)) (Y : A n) :=
  univ.filter fun i : Fin n => Y.val i = σ i

def pull (V : A n) (D : Finset (Fin n)) := D.map V.val.symm.toEmbedding

def meet (U W : Finset (Fin n)) (V : A n) : ℝ :=
  ∑ x ∈ U, bit (V.val x ∈ W)

def centre (σ : Equiv.Perm (Fin n)) (V W : A n) :=
  σ * V.val * W.val⁻¹ * σ⁻¹

def eligible (S : Finset (A n)) (r a : ℝ) (σ : Equiv.Perm (Fin n))
    (V : ArrayG n (m+1)) (R : ArrayG n m) : Prop :=
  ∀ i : Fin m, R i ∈ family S (4*r) (3*a) (centre σ (V i.succ) (V 0))

def keys (S : Finset (A n)) (r a : ℝ) (σ : Equiv.Perm (Fin n))
    (V : ArrayG n (m+1)) :=
  univ.filter (eligible S r a σ V)

end Babai.Alt.Agreement
end
