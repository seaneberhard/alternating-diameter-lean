import Six.CyclePredict
import Quantitative.Divisors

/-!
# The n-shift prediction bound for the existing training law

Paper.tex, lines 198–211. Identify the concrete uniform trial on a training
sample and a shift with the independent average in CyclePredict.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Decoder
namespace Six.CycleTraining
open Classical

variable {n u d : ℕ} {B : Finset (A n)} {W t : ℝ} {g : A n}
  {l : Look n u} {hb : B.Nonempty} {hf : (colour g d).Nonempty}

def labels (l : Look n u) (v : Sample n u) (y : Fin n) : Finset (Fin n) :=
  l v.2 (outcome v) (v.1.val y)

lemma trial (hb : B.Nonempty) (hf : (colour g d).Nonempty) (l : Look n u)
    (hn : (range n).Nonempty) (x z : Fin n) :
    (Law.uniform ((hb.product (pool_ready hf u)).product hn)).prob
      (fun v => allows g l v x z) =
    CyclePredict.testProb g.val (Law.uniform (hb.product (pool_ready hf u))).mean
      (labels l) x z := by
  rw [Law.prob, Law.uniform_pair (hb.product (pool_ready hf u)) hn, CyclePredict.testProb, Fintype.card_fin]
  congr 1
  funext v
  change ((range n).card:ℝ)⁻¹ * (∑ i ∈ range n, bit (allows g l (v,i) x z)) = _
  rw [card_range, CyclePredict.shiftProb, div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : allows g l (v,i) x z
  · rw [bit, ite_eq_left h]
    exact (ite_eq_left h).symm
  rw [bit, ite_eq_right h]
  exact (ite_eq_right h).symm

/-- The probability for two independent successful trials is the square
of the one-trial probability, averaged over the n available shifts. -/
theorem pairs (h : Trained hb hf l W t) (p : Peak g d) (hw : 0 < W) (hn : (range n).Nonempty) :
    ∑ x ∈ colour g d, ∑ z,
      (Law.uniform ((hb.product (pool_ready hf u)).product hn)).prob
        (fun v => allows g l v x z) ^ 2 ≤
      (colour g d).card * (2 * W ^ 2 * (1 + log (n:ℝ)) * Factors.count d) := by
  have peak : CyclePredict.Peak g.val d := ⟨p.positive, p.bound⟩
  have e : Factors.divisors d = d.divisors := by
    ext k
    rw [Factors.mem p.pos, Nat.mem_divisors, and_iff_left p.pos.ne']
  have bound := CyclePredict.pairs_old_bound (Law.uniform (hb.product (pool_ready hf u))).cap
    (labels l) (W := W) (fun _ _ _ => h.1 _ _ _) peak hw.le
  rw [Fintype.card_fin] at bound
  simp_rw [trial hb hf l hn]
  rw [Factors.count, e]
  exact bound

end Six.CycleTraining
end
