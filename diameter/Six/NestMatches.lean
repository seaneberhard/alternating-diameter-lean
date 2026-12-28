import Six.NestRuns
import Six.OrbitExposeTail

/-!
# Equality patterns of two tails

The two injective traces have the same length. Their shared vertices
form a partial matching of the two time axes.
-/

noncomputable section
open Finset Equiv Classical
namespace Six.NestMatches
open NestRuns

variable {n L L' : ℕ}


def align (he : L' = L) (Y : Fin (L'+1) ↪ Fin n) : Fin (L+1) ↪ Fin n := he ▸ Y


theorem align_get (he : L' = L) (Y : Fin (L'+1) ↪ Fin n) (j : Fin (L'+1)) :
    align he Y (Fin.cast (congrArg Nat.succ he) j) = Y j := by
  subst L
  rfl

end Six.NestMatches
