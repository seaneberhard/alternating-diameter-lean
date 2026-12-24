import Improved.Mean

/-!
# A lower bound for the second moment including the diagonal
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {budget : ℕ}
variable {B : Finset (A n)} {μ : Babai.Law B}
variable {Y : Sym n → Finset (Fin n)} {U : Finset (Fin n)} {i j l : Fin n}

lemma Target.second_lo (a : Target μ T Y d) (h : Sample μ (δ n) budget)
    (hw : ∀ i ∈ W, i ∉ T) (hd : 100*d ≤ 51*n) (small : 20*W.card ≤ n) :
    (1-20*δ n)*(expected W d)^2 + 3/8*expected W d ≤
      μ.mean (fun w => tally Y W w.val ^2) := by
  let p := (d:ℝ)/n
  have hp : 0 ≤ p := by unfold p; positivity
  have c : p ≤ 51/100 := by
    unfold p
    rw [div_le_iff₀ h.tall.pos]
    linarith only [show 100*(d:ℝ) ≤ 51*n by exact_mod_cast hd]
  let s := (1-20*δ n)*p^2 - 2*p/n
  have ev (i : Fin n) (hi : i ∈ W) (j : Fin n) (hj : j ∈ W) :
      s + (if j = i then 19/40*p else 0) ≤
      μ.mean (fun w => hit Y i w.val * hit Y j w.val) := by
    split
    next e =>
      subst j
      simp only [hit_sq]
      apply le_trans _ (a.lo h (hw i hi))
      change s + 19/40*p ≤ (1-5*δ n)*p
      have b := tiny h.tall
      unfold s
      linarith only [mul_le_mul_of_nonneg_right c hp,mul_nonneg b.1.le (sq_nonneg p),
        show (0:ℝ) ≤ 2*p/n by positivity,mul_le_mul_of_nonneg_right b.2 hp,hp]
    next ne =>
      rw [add_zero]
      exact a.two_lo h (hw i hi) (hw j hj) ne
  have e : μ.mean (fun w => tally Y W w.val^2) =
      ∑ i ∈ W, ∑ j ∈ W, μ.mean (fun w => hit Y i w.val*hit Y j w.val) := by
    simpa only [mul_one] using square_linear μ Y W (fun _ => 1)
  rw [e]
  have b (i : Fin n) (hi : i ∈ W) :
      (W.card:ℝ)*s + 19/40*p ≤ ∑ j ∈ W, μ.mean
        (fun w => hit Y i w.val*hit Y j w.val) := by
    simpa [sum_add_distrib,hi] using sum_le_sum (ev i hi)
  apply le_trans _ (sum_le_sum b)
  rw [sum_const,nsmul_eq_mul]
  have cap : (W.card:ℝ)/n ≤ 1/20 := by
    rw [div_le_iff₀ h.tall.pos]
    linarith only [show 20*(W.card:ℝ) ≤ n by exact_mod_cast small]
  have z := mul_le_mul_of_nonneg_right cap (show 0 ≤ (W.card:ℝ)*p by positivity)
  change (1-20*δ n)*((W.card:ℝ)*p)^2 + 3/8*((W.card:ℝ)*p) ≤ _
  unfold s
  simp only [div_eq_mul_inv] at z ⊢
  linarith only [z]

end Diameter250.Initial
