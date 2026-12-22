import Reduction.ReadPlain
import Reduction.ReadMixedSmooth
import Reduction.Selection

/-! Query estimates for arbitrary permutations. The signed estimate charges
the uniform mean of the absolute value, even if the test has both signs. -/

noncomputable section
open Real Finset
namespace Babai.Alt.Reading.Plain
open Slot

variable {n k a : ℕ} {B : Finset (Perms n)} {μ : Law B}
  {U : Finset (Fin n)} {ε L : ℝ}

lemma query_diff {f : Sym n → ℝ} (h : μ.Mixes (Tuples n k) ε)
    (hk : k+2 ≤ n) (hu : U.card ≤ k) (hf : Queries U f) (pos : ∀ v, 0 ≤ f v) :
    |μ.mean f - (randomPerm n).mean f| ≤ ε * (randomPerm n).mean f :=
  MixedSmooth.query_diff h (by omega) hu hf pos

/-- Apply the relative estimate to both parts of a signed test.
Only the sampled tuple needs to fit in the domain. -/
lemma query_relative {f : Sym n → ℝ} (h : μ.Mixes (Tuples n k) ε)
    (hk : k ≤ n) (hu : U.card ≤ k) (hf : Queries U f) :
    |μ.mean f - (randomPerm n).mean f| ≤ ε * (randomPerm n).mean (fun v => |f v|) := by
  have a := MixedSmooth.query_diff (φ := fun v => |f v| + f v) h hk hu
    (fun v w e => congrArg (fun t : ℝ => |t| + t) (hf v w e)) (fun v => by linarith [neg_le_abs (f v)])
  have b := MixedSmooth.query_diff (φ := fun v => |f v| - f v) h hk hu
    (fun v w e => congrArg (fun t : ℝ => |t| - t) (hf v w e)) (fun v => sub_nonneg.mpr (le_abs_self _))
  rw [μ.mean_add, (randomPerm n).mean_add] at a
  rw [μ.mean_sub, (randomPerm n).mean_sub] at b
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1, (abs_le.mp b).2],
    by linarith only [(abs_le.mp a).2, (abs_le.mp b).1]⟩

lemma query_error_sharp {f : Sym n → ℝ} (h : μ.Mixes (Tuples n k) ε)
    (hk : k+2 ≤ n) (hu : U.card ≤ k) (hf : Queries U f) (he : 0 ≤ ε)
    (size : ∀ v, |f v| ≤ L) :
    |μ.mean f - (randomPerm n).mean f| ≤ ε * L :=
  (query_relative h (by omega) hu hf).trans (mul_le_mul_of_nonneg_left
    ((randomPerm n).cap _ L (fun v _ => size v)) he)

lemma query_error {f : Sym n → ℝ} (h : μ.Mixes (Tuples n k) ε)
    (hk : k+2 ≤ n) (hu : U.card ≤ k) (hf : Queries U f) (he : 0 ≤ ε)
    (size : ∀ v, |f v| ≤ L) :
    |μ.mean f - (randomPerm n).mean f| ≤ ε * (2*L) :=
  (query_error_sharp h hk hu hf he size).trans (mul_le_mul_of_nonneg_left
    (by linarith [(abs_nonneg _).trans (size 1)]) he)

def gap (μ : Law B) (F : Test n a) (P : Listing n a) :=
  μ.mean (F P) - (randomPerm n).mean (F P)

end Babai.Alt.Reading.Plain
end
