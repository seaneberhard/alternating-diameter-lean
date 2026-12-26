import Thirteen.Account
import Faster.Batch
import Thirteen.Damp
import Faster.Posterior

/-! §6. Merge the two independent prefix tests on the same word.
The reciprocal bound is taken before conditioning on success. -/
noncomputable section
open Real Finset Vtlean.NonVN Diameter250 Diameter250.XIII
namespace Babai.Alt.Reading.Thirteen
open Classical Overlap

variable {n k i j q : ℕ} {S D' : Finset (A n)} {r : ℝ}
    {μ : Law (ball S r)} {F : Finset (Fin n)}

private lemma layer_reciprocal (S : Finset (A n)) (r : ℝ) :
    exp (4855/10000*volume S r) * exp (4855/10000*volume S r) /
      (ball S r).card ≤ exp (-(29/1000:ℝ)*volume S r) := by
  have vol : exp (volume S r) = ((ball S r).card:ℝ) :=
    Real.exp_log (Vtlean.NonVN.card_pos _ _)
  rw [← Real.exp_add, ← vol, ← Real.exp_sub]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- Harmonic contraction on a layer with prefix blocks of sizes i and j. -/
theorem random_layer13 (hn : Room n) (hi : 2*i ≤ k) (hj : 2*j ≤ k)
    (hk : start n ≤ k) (hq : q = (146*k+999)/1000)
    (small : (k:ℝ) ≤ (n:ℝ)^(2/1000:ℝ))
    (hr : 0 ≤ r) (sep : Separated804 S (100*r))
    (big : 4*k ≤ n) (enough : 4*k ≤ F.card)
    (many : (n:ℝ)^(499/1000:ℝ) ≤ F.card)
    (hb : (ball S r).Nonempty)
    (len : ∀ v ∈ ball S r, ∀ x ∈ ball S r, v*x ∈ D')
    (hm : μ.Mixes (Tuples n k) (precision n k))
    (rpt : Forecast13 (ball S r) F (exp (4855/10000*volume S r)) ((ball S r).card:ℝ)
      ((n:ℝ)^(2685/100000:ℝ)))
    (fin : ((n:ℝ)^(2685/100000:ℝ))^(i+j) * (4*chargePins n F.card (i+j) *
        (((F.card:ℝ)/n)^(i+j) * (n:ℝ)^(-(1886/10000:ℝ)*q))) ≤
      ((1/8192:ℝ)^2*((F.card:ℝ)/(4096*n))^(i+j) * rate n k (44/145000))^2) :
    OnLayer (μ.product (Law.uniform hb) len) (i+j+q) (rate n k (44/145000)) := by
  have hk1 : 100000 ≤ k := by
    refine le_trans ?_ hk
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_ofNat]
    exact (show (100000:ℝ) ≤ (10000:ℝ)^2 by norm_num).trans
      ((pow_le_pow_left₀ (by norm_num) hn.L 2).trans (start_sq n))
  have fpos : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (by omega)
  have npos := hn.pos
  have split (x y : ℝ) : x^2 * y^(i+j) = x*y^i*(x*y^j) := by
    rw [sq, pow_add, mul_mul_mul_comm]
  have charge : 4*chargePins n F.card (i+j) =
      2*chargePins n F.card i * (2*chargePins n F.card j) := by
    unfold chargePins
    rw [← split, show (2:ℝ)^2 = 4 by norm_num]
  rw [pow_add ((n:ℝ)^(2685/100000:ℝ)), charge, split (1/8192) ((F.card:ℝ)/(4096*n))] at fin
  let s := exp (4855/10000*volume S r)
  have hs : 0 ≤ s := (Real.exp_pos _).le
  have hw : 0 ≤ (n:ℝ)^(2685/100000:ℝ) := by positivity
  refine random_damp_sq (p:=i+j) (q:=q) (μ:=μ)
    (U:=(2*(chargePins n F.card i)^2)*(2*(chargePins n F.card j)^2))
    (hi:=2*chargePins n F.card i * (2*chargePins n F.card j)) (s:=s*s)
    (c:=((F.card:ℝ)/n)^(i+j)*(n:ℝ)^(-(1886/10000:ℝ)*q))
    hb len (by positivity) (by positivity) (by unfold rate; positivity) fin ?_
  intro P
  let left := oneBatch13 (by omega) (by omega) hk1 small hm many enough rpt hs hw
    hi (cut i j P).1
  let right := oneBatch13 (by omega) (by omega) hk1 small hm many enough rpt hs hw
    hj (cut i j P).2
  let b := merge (P:=P) hb left right
  refine ⟨b,?_⟩
  intro u hu off norm
  let H := fun (t : A n × A n) (z : A n × b.Aux) =>
    Report.words (ball S r ×ˢ b.pool) (b.code t) (b.code t z)
  refine Babai.Alt.Reading.Arrow.posterior_bound13 (P:=P) (u:=u)
    hn hk small hr sep hi hj hq hm many hu norm off
    (Law.uniform (hb.product b.ready)) H (fun _ _ => Report.words_subset) ?_ ?_
  · intro t z hz
    exact Fibre.words_ready (mem_image_of_mem (b.code t) hz)
  intro t ht
  exact (Fibre.batch_reciprocal b hb (v:=t) ht).trans (layer_reciprocal S r)

end Babai.Alt.Reading.Thirteen
end
