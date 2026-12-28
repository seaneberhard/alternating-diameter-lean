import Six.OrbitTailOne
import Six.NestRunCharge

/-! Summation over all origins, assignments and departure positions
after charging a pair of distinct continuations. Paper.tex lines 970–977. -/
noncomputable section
open Equiv Finset Classical Babai.Alt Diameter250
namespace Six.OrbitTailTwo

open NestChain NestKernel OrbitExpose OrbitExposeTail OrbitTail OrbitFreshPath NestRunCharge
open OrbitTailSplit (tail TailOK)
open NestSigned (steps)

variable {n j e : ℕ}

def T (L : ℕ) : ℝ := 2*((L:ℝ)+1)

theorem double (hn : Tall n) (he : (2:ℝ)^e ≤ (n:ℝ)^(0.01595:ℝ))
    (h : Perm (Fin n)) (hs : NestSquare.fixed (h^2) < (n:ℝ)^(0.804:ℝ))
    (branch : ∀ {j : ℕ} {P : Prior n j} {U : Prior n j × Prior n j}
      {g : Pair n} {z : Fin n} {a b : Signs (steps n)},
      Path (first h g) (second h g) (expand j false) P →
      forkCell h P U z g → a ≠ b → size j + 4*(tail j a).length + 12 ≤ n →
      (T (tail j a).length)^4/n ≤ 1/2 →
      uniform (fun g' => forkCell h P U z g' ∧ OrbitTailSum.meet h P z a b g') ≤
        (1+2*(T (tail j a).length)^12/n) * (n:ℝ)⁻¹ *
          (scale n (size j) (tail j a).length * uniform (forkCell h P U z))) :
    ∀ j < e, ∀ x a b, a ≠ b →
      uniform (pairEvent h j x a b) ≤
        (1 + (n:ℝ)^(-0.18:ℝ)/1000) * (n:ℝ)⁻¹ * uniform (fun g => goodRaw h g j x) := by
  intro j hj x a b ne
  obtain ⟨bound,_,large,small,last⟩ := OrbitSlack.slack hn he hj a h hs
  apply OrbitTailSum.double
  intro P U z g hp hc
  refine (branch hp hc ne bound small).trans ?_
  rw [← mul_assoc,mul_right_comm _ (n:ℝ)⁻¹]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (OrbitSwap.nn _)
  have ε := OrbitMargins.margin (c:=-0.18) hn le_rfl (by norm_num)
  have pos : 0 ≤ scale n (size j) (tail j a).length := by
    have hd := D_pos (k:=size j) (L:=(tail j a).length) bound
    unfold scale
    positivity
  have l : 1+2*(T (tail j a).length)^12/n ≤ 1+(n:ℝ)^(-0.18:ℝ)/10000 := by
    exact add_le_add_right last 1
  refine (mul_le_mul l large pos (by positivity)).trans ?_
  linarith only [ε.pos,mul_le_mul_of_nonneg_left ε.cap ε.pos]

end Six.OrbitTailTwo
#print axioms Six.OrbitTailTwo.double
