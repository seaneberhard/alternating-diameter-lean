import GridEnergy

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.ThinEnergy
open Core GridEnergy

variable {n l K : ℕ} {P : Type} [Fintype P] [NeZero n] [NeZero l] [NeZero K]

/-- If the two marginals given each grid equal the same law, the expected
sampled discrepancy is at most four times the original defect. -/
theorem energy (b : Law (A n)) (X : Arr P n)
    (J : (Fin K → Grid P n l) → Law (A n × A n))
    (hc : ∀ z, (J z).IsCoupling b b)
    (ha : ∀ z, ∀ p ∈ (J z).support, ∀ k i,
      move p.1 (pick (z k) i) = move p.2 (pick (z k) i)) :
    (unif (Fin K → Grid P n l)).ex
      (fun z => (J z).ex (fun p => sampled X z (p.2.val⁻¹ * p.1.val))) ≤
      4 * b.ex (err X) := by
  let ν := unif (Fin K → Grid P n l)
  apply (ν.ex_mono (fun z => conditioned X z b (J z) (hc z) (ha z))).trans_eq
  rw [ν.ex_const_mul, ν.ex_comm b (fun z g => many (column X g) z)]
  apply congrArg (fun c : ℝ => 4 * c)
  refine Law.ex_congr _ fun g => ?_
  exact mean_many (l := l) (K := K) (column X g)


end Diameter250.Faster.Independent.ThinEnergy
end
