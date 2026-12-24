import Reduction.Groups

noncomputable section -- Babai.SlotFlat
/-! Uniform averages on finite types and exchange of independent inputs. -/

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Slot
open Classical
variable {n a b k j t : ℕ} {S B : Finset (A n)} {μ : Law B}
  {r R ε δ L : ℝ} {x y z : Fin n} {P Q T W : Finset (Fin n)}

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

abbrev flat (X : Type) [Fintype X] [Nonempty X] : Law (univ : Finset X) :=
  Law.uniform univ_nonempty

lemma flat_mean (f : X → ℝ) : (flat X).mean f = unif f := by
  change ((univ : Finset X).card:ℝ)⁻¹ * ∑ x, f x = _
  rw [card_univ]
  rfl

lemma flat_count (p : X → Prop) [DecidablePred p] :
    (flat X).prob p = ((univ.filter p).card:ℝ) / Fintype.card X := by
  rw [Law.prob,flat_mean,unif,bit_sum,div_eq_inv_mul]

lemma flat_point (x : X) : (flat X).prob (fun y => y = x) = (Fintype.card X:ℝ)⁻¹ := by
  rw [flat_count,show univ.filter (fun y => y = x) = {x} by ext;simp,card_singleton,Nat.cast_one,one_div]

lemma flat_shift (v : X → X) (h : Function.Injective v) (f : X → ℝ) :
    (flat X).mean (fun x => f (v x)) = (flat X).mean f :=
  Law.reindex_uniform univ_nonempty v (fun _ _ => mem_univ _) h.injOn _

def Pins (g : A n) (T : Finset (Fin n)) := ∀ x ∈ T, g.val x = x

end Babai.Alt.Slot
end
