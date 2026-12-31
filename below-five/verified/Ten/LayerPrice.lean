import Ten.PrefixInduction
import Ten.NormTransfer

/-!
# Isolating one harmonic trace by a signed projection

At level k the signed measure that vanishes on all levels below k
has exactly the degree k trace of the original measure.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X K : Type*} [Fintype I] [Fintype X] [Fintype K]
    {b r k p t d : ℕ} {q : ℝ}
variable (w : Perm X → ℝ)

theorem topTrace (hr : 0 < r) (large : 2*r ≤ Fintype.card X) (hp : 0 < p) :
    (Twist.matrix (Fin r) (high (r-1) w) id ^ p).trace =
      mass w id (Fin r) p := by
  rw [totalMass _ _ large,sum_eq_single r]
  · rw [massAt,Nat.choose_self,Nat.cast_one,one_mul,mass,mass,
      highPiece _ (by omega : r-1 < r)]
  · intro k hk hkr
    have h : k ≤ r-1 := by have := mem_range.mp hk; omega
    rw [massAt,mass,lowPiece w h,zero_pow hp.ne',map_zero,mul_zero]
  · simp

theorem topHS (hr : 0 < r) (large : 2*r ≤ Fintype.card X)
    (sym : ∀ g, w g⁻¹ = w g) :
    HS (high (r-1) w) r = mass w id (Fin r) 2 := by
  rw [HS,sumSquares (highInv _ sym),topTrace w hr large (by decide : 0 < 2)]

theorem highOp (f : Row (Fin k) X) (hf : Pure f) (h : b < k) :
    op (high b w) id (Fin k) f = op w id (Fin k) f :=
  congrArg (fun L : Module.End ℝ (space (Fin k) X) =>
    (L ⟨f,hf⟩).val) (highPiece w h)

theorem isolated (hr : 0 < r) (hq : 0 ≤ q) (v : PureAt w (Fin r) q) :
    NormAt (high (r-1) w) (Fin r) q := by
  apply fromPure hq
  intro S
  let k := Fintype.card ↥S
  have le : k ≤ r := by simpa [k] using card_le_univ S
  refine pureEquiv (Fintype.equivFin ↥S).symm _ ?_
  intro f hf
  change mag (op (high (r-1) w) id (Fin k) f) ≤ q * mag f
  rcases le.eq_or_lt with h|h
  · rw [highOp w f hf (by omega : r-1 < k)]
    have b : PureAt w (Fin k) q := by rw [h]; exact v
    exact b _ hf
  · rw [op_matrix,lowVanish w (show k ≤ r-1 by omega),map_zero,LinearMap.zero_apply]
    simpa [mag,E] using mul_nonneg hq (magNN f)

end Ten.Reload
end

/-!
## From a norm bound to a bound for the diagonal of any power
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X K : Type*} [Fintype I] [Fintype X] [Fintype K]
    {b r k p t d : ℕ} {q : ℝ}
variable {v : Perm X → ℝ}

theorem normPow (h : NormAt v I q) (hq : 0 ≤ q) (m : ℕ) (f : Row I X) :
    mag ((op v id I ^ m) f) ≤ q^m * mag f := by
  induction m with
  | zero => simp only [pow_zero,one_mul,one_apply_eq_self,le_refl]
  | succ m ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_assoc]
    exact (h _).trans (mul_le_mul_of_nonneg_left ih hq)

def spike {Y : Type*} (x : Y) (y : Y) : ℝ := if y = x then 1 else 0

theorem spikeNorm {Y : Type*} [Fintype Y] (x : Y) : mag (spike x) = 1 := by
  simp [mag,E,spike,ite_pow]

theorem atSpike {Y : Type*} [Fintype Y] (A : Matrix Y Y ℝ) (x : Y) :
    A.toLin' (spike x) x = A x x := by
  simp [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,spike]

theorem entryPow (h : NormAt v I q) (hq : 0 ≤ q) (m : ℕ) (x : I ↪ X) :
    (Twist.matrix I v id ^ m) x x ≤ q ^ m := by
  have a := normPow h hq m (spike x)
  rw [spikeNorm,mul_one,op_matrix,← Matrix.toLin'_pow] at a
  rw [← atSpike (Twist.matrix I v id ^ m) x]
  exact (le_abs_self _).trans ((magCoord _ _).trans a)

theorem tracePow (h : NormAt v I q) (hq : 0 ≤ q) (m : ℕ) :
    (Twist.matrix I v id ^ m).trace ≤ (Fintype.card X:ℝ)^Fintype.card I * q^m := by
  have a := sum_le_sum (s:=univ) (fun x _ => entryPow h hq m x)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_embedding_eq] at a
  exact a.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.descFactorial_le_pow (Fintype.card X) (Fintype.card I))
    (pow_nonneg hq _))

end Ten.Reload
end

/-!
## Paying for the multiplicity and dimension of each harmonic layer
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X K : Type*} [Fintype I] [Fintype X] [Fintype K]
    {b r k p t d : ℕ} {q : ℝ}
variable {v : Perm X → ℝ}

theorem massBound (hr : 0 < r) (large : 2*r ≤ Fintype.card X) (hp : 0 < p)
    (hq : 0 ≤ q) (h : PureAt v (Fin r) q) :
    mass v id (Fin r) p ≤ (Fintype.card X:ℝ)^r * q^p := by
  rw [← topTrace v hr large hp]
  simpa only [Fintype.card_fin] using tracePow (isolated v hr hq h) hq p

def Affordable (n r p : ℕ) (q : ℝ) :=
  ((n:ℝ)^r)^3 * q^p ≤ 1

theorem payDegree {i : ℕ} (hr : i < d) (large : 2*d ≤ Fintype.card X)
    (hp : 0 < p) (hq : 0 ≤ q) (h : PureAt v (Fin (i+1)) q)
    (price : Affordable (Fintype.card X) (i+1) p q) :
    Fintype.card X * weight v id d p i ≤ 1 := by
  let n := (Fintype.card X:ℝ)
  let D := n^(i+1)
  have h1 : 1 ≤ n := by
    unfold n
    exact_mod_cast (by omega : 1 ≤ Fintype.card X)
  have cp : (d.choose (i+1):ℝ) ≤ D := by
    unfold D n
    exact_mod_cast (Nat.choose_le_pow d (i+1)).trans
      (Nat.pow_le_pow_left (by omega : d ≤ Fintype.card X) _)
  have h2 := massBound (Nat.succ_pos i) (by omega) hp hq h
  have h3 : n ≤ D := le_self_pow₀ h1 (Nat.succ_ne_zero _)
  have dn := h1.trans h3
  have nn : 0 ≤ D := zero_le_one.trans dn
  unfold weight
  calc
    _ ≤ n * ((d.choose (i+1):ℝ) * (D * q^p)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    _ ≤ D * (D * (D * q^p)) := mul_le_mul h3
      (mul_le_mul_of_nonneg_right cp (by positivity)) (by positivity) nn
    _ = D^3 * q^p := by ring
    _ ≤ 1 := price

theorem payTrace [Nonempty X] (large : 2*d ≤ Fintype.card X) (hp : 0 < p)
    (total : ∑ g, v g = 1)
    (paid : ∀ k, 0 < k → k ≤ d → ∃ q, 0 ≤ q ∧ PureAt v (Fin k) q ∧
      Affordable (Fintype.card X) k p q) :
    (Twist.matrix (Fin d) v id ^ p).trace ≤ 2 := by
  have n : 0 < (Fintype.card X:ℝ) := by positivity
  have cost (i : ℕ) (h : i ∈ range d) : Fintype.card X * weight v id d p i ≤ 1 := by
    obtain ⟨q,hq,pure,price⟩ := paid _ (Nat.succ_pos i) (mem_range.mp h)
    exact payDegree (mem_range.mp h) large hp hq pure price
  have a := sum_le_sum cost
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at a
  have le : (d:ℝ) ≤ Fintype.card X := by exact_mod_cast (show d ≤ Fintype.card X by omega)
  rw [trace_weights v id total le_rfl large]
  apply le_of_mul_le_mul_left _ n
  rw [mul_add,mul_one]
  linarith only [a,le]

end Ten.Reload
end

/-!
## The first nonconstant degrees of the old law

The decay rate is proportional to the degree, even in degree one.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X K : Type*} [Fintype I] [Fintype X] [Fintype K]
    {b r k p t d : ℕ} {q : ℝ}
variable {μ : K → ℝ} {g : K → Perm X}

theorem perDegree {x : ℝ} (hr : 0 < r) (hs : 100*r ≤ t) (hp : 0 < p)
    (nn : 0 ≤ x) (budget : (t.choose r:ℝ) * x ≤ 3) :
    x^(p*2) ≤ (1/4:ℝ)^(r*p) * x := by
  have h := quarter hr hs nn budget
  have e := h.trans (pow_le_one₀ (by norm_num) (by norm_num))
  apply le_trans (pow_le_pow_of_le_one nn e (show p+1 ≤ p*2 by omega))
  rw [pow_succ,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn h _) nn

theorem oldDecay (hr : 0 < r) (hs : 100*r ≤ t) (hp : 0 < p)
    (ht : 2*t ≤ Fintype.card X) (pos : (Twist.matrix (Fin t) μ g).PosSemidef)
    (low : (Twist.matrix (Fin t) μ g).trace ≤ 3) :
    mass μ g (Fin r) (p*2) ≤ (1/4:ℝ)^(r*p) * 3 := by
  have hrt : r ≤ t := by omega
  obtain ⟨d,a,nn,e⟩ := degree_sums μ g (by simpa using ht) pos (r:=r) (by simpa)
  have q := smallMass hrt ht pos low
  unfold massAt mass at q
  rw [e] at q
  simp only [pow_one] at q
  have b : ∑ i, a i ≤ 3 := by
    have h1 : (1:ℝ) ≤ t.choose r := by exact_mod_cast Nat.choose_pos hrt
    exact (le_mul_of_one_le_left (sum_nonneg fun i _ => nn i) h1).trans q
  unfold mass
  rw [e]
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity :
    (0:ℝ) ≤ (1/4:ℝ)^(r*p)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := single_le_sum (s:=univ) (f:=a) (fun z _ => nn z) (mem_univ i)
  exact perDegree hr hs hp (nn i) ((mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (t.choose r))).trans q)

theorem oldHS {w : Perm X → ℝ} (hr : 0 < r) (hs : 100*r ≤ t) (hp : 0 < p)
    (ht : 2*t ≤ Fintype.card X)
    (pos : (Twist.matrix (Fin t) μ g).PosSemidef)
    (low : (Twist.matrix (Fin t) μ g).trace ≤ 3)
    (law : Twist.matrix (Fin r) w id = Twist.matrix (Fin r) μ g ^ p)
    (sym : ∀ x, w x⁻¹ = w x) :
    HS (high (r-1) w) r ≤ (1/4:ℝ)^(r*p) * 3 := by
  rw [topHS w hr (by omega) sym,powerMass law]
  exact oldDecay hr hs hp ht pos low

end Ten.Reload
end

/-!
## The contribution to the new trace of degrees below the cutoff
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X K : Type*} [Fintype I] [Fintype X] [Fintype K]
    {b r k p t d : ℕ} {q : ℝ}
def oldRate (p : ℕ) := 2 * (1/2:ℝ)^p

theorem oldRateNN : 0 ≤ oldRate p := by unfold oldRate; positivity

theorem canPay {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 0 < m)
    (tiny : (n:ℝ)^3 * oldRate p ≤ 1) :
    Affordable n k m ((oldRate p ^ k)^2) := by
  have h0 : 0 ≤ oldRate p := oldRateNN
  have h1 : oldRate p ≤ 1 := (le_mul_of_one_le_left h0
    (one_le_pow₀ (by exact_mod_cast hn : 1 ≤ (n:ℝ)))).trans tiny
  have a : ((n:ℝ)^3 * oldRate p)^k ≤ 1 := pow_le_one₀ (mul_nonneg (by positivity) h0) tiny
  unfold Affordable
  rw [mul_pow,← pow_mul,Nat.mul_comm 3 k,pow_mul] at a
  rw [← pow_mul (oldRate p ^ k)]
  have d := pow_le_pow_of_le_one (pow_nonneg h0 k) (pow_le_one₀ h0 h1)
    (show 1 ≤ 2*m by omega)
  rw [pow_one] at d
  exact (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ ((n:ℝ)^k)^3)).trans a

theorem oldCost (hr : 0 < r) :
    (1/4:ℝ)^(r*p)*3 ≤ (oldRate p ^ r)^2 := by
  unfold oldRate
  rw [mul_pow,mul_pow,mul_comm _ (3:ℝ),← pow_mul,← pow_mul (1/2:ℝ) p r,← pow_mul (1/2:ℝ)]
  have eq : ((1:ℝ)/4)^(r*p) = (1/2:ℝ)^(p*r*2) := by
    rw [show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num,← pow_mul]
    congr 1
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (3:ℝ) ≤ 2^2).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)

theorem firstNorm {w : Perm X → ℝ} (hr : 0 < r)
    (h : HS (high (r-1) w) r ≤ (1/4:ℝ)^(r*p)*3) :
    PureAt w (Fin r) (oldRate p ^ r) := by
  intro f hf
  rw [← highOp w f hf (by omega : r-1 < r)]
  apply magMul (pow_nonneg oldRateNN r)
  exact (hsOp _ _ _).trans (mul_le_mul_of_nonneg_right (h.trans (oldCost hr)) (nn _))

end Ten.Reload
end

#print axioms Ten.Reload.topTrace
#print axioms Ten.Reload.topHS
#print axioms Ten.Reload.highOp
#print axioms Ten.Reload.isolated
#print axioms Ten.Reload.normPow
#print axioms Ten.Reload.entryPow
#print axioms Ten.Reload.tracePow
#print axioms Ten.Reload.massBound
#print axioms Ten.Reload.payDegree
#print axioms Ten.Reload.payTrace
#print axioms Ten.Reload.oldDecay
#print axioms Ten.Reload.oldHS
#print axioms Ten.Reload.canPay
#print axioms Ten.Reload.oldCost
#print axioms Ten.Reload.firstNorm
