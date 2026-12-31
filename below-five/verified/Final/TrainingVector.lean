import Final.Scaled
import Formation.Step26

/-!
# Obtaining an element of large order from a short tuple law
-/
open Real Filter Finset Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain
open scoped Classical
noncomputable section
open Six
namespace Conclude
variable {n k : ℕ} {g : A n} {ξ : SumSpace (A n) k} {μ : Law (A n)}

theorem orderInput : OrderInput := by
  filter_upwards [Diameter250.eventually_room] with n hn
  exact foundOrder hn (fun _ l => OrbitWitness.from_level hn l)

end Conclude
end
#print axioms Conclude.orderInput
