import Coordinates

/-!
Zero extension and normalisation for the opening gap. For the clipped
eigenvector, mass_tensor converts the counting energy to Core.mass and
dist_tensor transfers the clipping cost exactly. err_tensor transfers the
word displacement before averaging over either of the two word laws.
No lower bound on the degree or distinctness probability is needed.
-/

noncomputable section
open Finset Real Vtlean.NonVN
open Babai.Alt (A Tuples)
namespace Diameter250.Faster.Independent.TensorMass
open Core Coord
variable {n p : ℕ}

theorem flat_injective : Function.Injective (flat (n := n) (p := p)) := by
  intro t u h
  apply SplitEigen.coords_injective
  have last := congrArg Prod.snd h
  refine Prod.ext ?_ last
  exact Function.Embedding.ext fun i =>
    congrArg (fun z : Input (Fin p) n × Fin n => z.1 i) h

theorem raw_marginal (f : Tuples n (p+1) → ℝ) (z : Input (Fin p) n) (i : Fin n) :
    raw f z i = Babai.marginal flat f (z,i) := by
  rw [raw, Babai.marginal]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : flat t = (z,i)
  · rw [ite_eq_left h, Babai.bit_yes h, one_mul]
  rw [ite_eq_right h, Babai.bit_no h, zero_mul]

theorem raw_flat (f : Tuples n (p+1) → ℝ) (t : Tuples n (p+1)) :
    raw f (flat t).1 (flat t).2 = f t := by
  rw [raw_marginal]
  exact Babai.marginal_inj flat_injective f t

theorem raw_energy (f : Tuples n (p+1) → ℝ) :
    (∑ z, ∑ i, (raw f z i)^2) = Babai.energy f := by
  have e := Babai.energy_marginal flat_injective f
  rw [Babai.energy_rows] at e
  simp only [raw_marginal]
  exact e

theorem tensor_sub (f g : Tuples n (p+1) → ℝ) :
    tensor (f-g) = tensor f - tensor g := by
  funext z i
  simp only [tensor, raw_marginal, Babai.marginal, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem flat_action (a : A n) (t : Tuples n (p+1)) :
    flat (a • t) = (move a (flat t).1, a.val (flat t).2) := rfl

theorem raw_action (f : Tuples n (p+1) → ℝ) (a : A n)
    (z : Input (Fin p) n) (i : Fin n) :
    raw f (move a z) (a.val i) = raw (fun t => f (a • t)) z i := by
  rw [raw, raw, ← Equiv.sum_comp (liftAct (p := p) a)
    (fun t => if flat t = (move a z,a.val i) then f t else 0)]
  refine sum_congr rfl fun t _ => ?_
  have e : flat (a • t) = (move a z, a.val i) ↔ flat t = (z,i) := by
    rw [flat_action]
    constructor
    · intro h
      refine Prod.ext ?_ (a.val.injective (congrArg Prod.snd h))
      exact funext fun j => a.val.injective
        (congrArg (fun w : Input (Fin p) n × Fin n => w.1 j) h)
    · intro h
      rw [h]
  change (if flat (a • t) = (move a z,a.val i) then f (a • t) else 0) = _
  simp only [e]

theorem shift_tensor (f : Tuples n (p+1) → ℝ) (a : A n) :
    shift (tensor f) a = tensor (fun t => f (a • t)) := by
  funext z i
  simp only [shift, tensor, raw_action]

variable [NeZero n]

theorem mass_tensor (f : Tuples n (p+1) → ℝ) :
    mass (tensor f) = Babai.energy f := by
  have hc : (Fintype.card (Input (Fin p) n) : ℝ) = (n : ℝ)^p := by
    simp only [Input, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [mass, ex_unif, hc, div_eq_iff (pow_ne_zero p hn), mul_comm (Babai.energy f)]
  simp only [tensor, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)^p),
    ← mul_sum, raw_energy]

theorem dist_tensor (f g : Tuples n (p+1) → ℝ) :
    Core.dist (tensor f) (tensor g) = Babai.energy (f-g) := by
  change mass (tensor f - tensor g) = _
  rw [← tensor_sub, mass_tensor]

theorem err_tensor (f : Tuples n (p+1) → ℝ) (a : A n) :
    err (tensor f) a = dev f a := by
  rw [err, shift_tensor, dist_tensor, Babai.energy, dev]
  exact sum_congr rfl fun t _ => sub_sq_comm (f t) (f (a • t))

end Diameter250.Faster.Independent.TensorMass
end
