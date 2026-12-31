import Ten.HarmonicPower
import Ten.TraceWeights
import Ten.ChooseRatios
import Mathlib.Tactic.Positivity
import Ten.LowProjection
import Ten.HalfLaw
import Ten.OperatorEnergy

/-!
# A spectral estimate for the middle degrees

The trace on t-tuples bounds every eigenvalue in degree r by the
trace allowance divided by the binomial coefficient. We use only
the bound 99^r for this coefficient when 100 r ≤ t.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r : ℕ} {I X : Type*} [Fintype I] [Fintype X]

variable {K : Type*} [Fintype K] {t p D : ℕ}
    {μ : K → ℝ} {g : K → Perm X}

def massAt (μ : K → ℝ) (g : K → Perm X) (t r p : ℕ) :=
  (t.choose r:ℝ) * mass μ g (Fin r) p

theorem totalMass (μ : K → ℝ) (g : K → Perm X) (ht : 2*t ≤ Fintype.card X) (p : ℕ) :
    (Twist.matrix (Fin t) μ g ^ p).trace =
      ∑ r ∈ range (t+1), massAt μ g t r p := by
  rw [harmonic_trace μ g (by simpa using ht),Fintype.card_fin]
  rfl

theorem massNN (hr : r ≤ t) (ht : 2*t ≤ Fintype.card X)
    (pos : (Twist.matrix (Fin t) μ g).PosSemidef) (p : ℕ) :
    0 ≤ mass μ g (Fin r) p := by
  obtain ⟨d,a,nn,e⟩ := degree_sums μ g (by simpa using ht) pos (r:=r) (by simpa)
  unfold mass
  rw [e]
  exact sum_nonneg fun i _ => pow_nonneg (nn _) _

theorem smallMass (hr : r ≤ t) (ht : 2*t ≤ Fintype.card X)
    (pos : (Twist.matrix (Fin t) μ g).PosSemidef)
    (low : (Twist.matrix (Fin t) μ g).trace ≤ 3) :
    massAt μ g t r 1 ≤ 3 := by
  have f : (Twist.matrix (Fin t) μ g ^ 1).trace ≤ 3 := by rwa [pow_one]
  rw [totalMass μ g ht] at f
  refine (single_le_sum (fun j hj => ?_) (mem_range.mpr (Nat.lt_succ_of_le hr))).trans f
  exact mul_nonneg (Nat.cast_nonneg _) (massNN (Nat.le_of_lt_succ (mem_range.mp hj)) ht pos _)

theorem quarter {x : ℝ} (hr : 0 < r) (hs : 100*r ≤ t)
    (nn : 0 ≤ x) (budget : (t.choose r:ℝ) * x ≤ 3) :
    x ≤ (1/4:ℝ)^r := by
  have h : (3:ℝ) * 4^r ≤ t.choose r := by
    apply le_trans _ (many hs)
    have h' := le_self_pow₀ (by norm_num : (1:ℝ) ≤ 3) hr.ne'
    refine (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ (4:ℝ)^r)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
  linarith only [budget,mul_le_mul_of_nonneg_right h nn]

theorem individualPower {x : ℝ} (hr : b < r) (hs : 100*r ≤ t) (hp : 0 < p)
    (nn : 0 ≤ x) (budget : (t.choose r:ℝ) * x ≤ 3) :
    x^(p*2) ≤ (1/4:ℝ)^(b*p) * x := by
  have h := quarter (by omega : 0 < r) hs nn budget
  have a := h.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr.le)
  have e := a.trans (pow_le_one₀ (by norm_num) (by norm_num))
  apply le_trans (pow_le_pow_of_le_one nn e (show p+1 ≤ p*2 by omega))
  rw [pow_succ,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn a _) nn

end Ten.Reload
end

/-!
## Powering the operator and then taking layers
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r : ℕ} {I X : Type*} [Fintype I] [Fintype X]

variable {K : Type*} [Fintype K] {t p D : ℕ} {μ : K → ℝ} {g : K → Perm X}

theorem gain (hr : b < r) (hs : 100*r ≤ t) (hp : 0 < p)
    (ht : 2*t ≤ Fintype.card X) (pos : (Twist.matrix (Fin t) μ g).PosSemidef)
    (low : (Twist.matrix (Fin t) μ g).trace ≤ 3) :
    mass μ g (Fin r) (p*2) ≤ (1/4:ℝ)^(b*p) * mass μ g (Fin r) 1 := by
  have hrt : r ≤ t := by omega
  obtain ⟨d,a,nn,e⟩ := degree_sums μ g (by simpa using ht) pos (r:=r) (by simpa)
  have q := smallMass hrt ht pos low
  unfold massAt mass at q
  rw [e] at q
  simp only [pow_one] at q
  unfold mass
  rw [e,e,mul_sum]
  simp only [pow_one]
  apply sum_le_sum
  intro i _
  have h := single_le_sum (s:=univ) (f:=a) (fun z _ => nn z) (mem_univ i)
  exact individualPower hr hs hp (nn i) ((mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (t.choose r))).trans q)

theorem powerVal (μ : K → ℝ) (g : K → Perm X) (p : ℕ)
    (f : space I X) : ((piece μ g I ^ p) f).val = (op μ g I ^ p) f.val := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih]
    rfl

theorem powerMass {w : Perm X → ℝ}
    (law : Twist.matrix (Fin r) w id = Twist.matrix (Fin r) μ g ^ p) (k : ℕ) :
    mass w id (Fin r) k = mass μ g (Fin r) (p*k) := by
  have e : piece w id (Fin r) = piece μ g (Fin r)^p := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    rw [powerVal]
    change op w id (Fin r) f.val = _
    rw [op_matrix,op_matrix,law,Matrix.toLin'_pow]
  rw [mass,mass,e,pow_mul]

end Ten.Reload
end

/-!
## The signed tail has small Hilbert–Schmidt norm

Here w represents p steps of the original positive law on tuples of
all lengths up to D. It need only be a signed weight for this estimate.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r : ℕ} {I X : Type*} [Fintype I] [Fintype X]

variable {K : Type*} [Fintype K] {t p D : ℕ}
    {μ : K → ℝ} {g : K → Perm X} {w : Perm X → ℝ}

theorem compareHigh (hs : 100*D ≤ t) (hp : 0 < p)
    (ht : 2*t ≤ Fintype.card X) (pos : (Twist.matrix (Fin t) μ g).PosSemidef)
    (low : (Twist.matrix (Fin t) μ g).trace ≤ 3)
    (law : ∀ j ≤ D, Twist.matrix (Fin j) w id = Twist.matrix (Fin j) μ g ^ p)
    (b : ℕ) (hr : r ≤ D) :
    massAt (high b w) id D r 2 ≤ (1/4:ℝ)^(b*p) * massAt μ g t r 1 := by
  unfold massAt
  rw [highTrace,mul_left_comm]
  have nn := massNN (by omega : r ≤ t) ht pos 1
  split
  next e =>
    rw [powerMass (law _ hr)]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.choose_le_choose _ (show D ≤ t by omega)))
      (gain e (by omega) hp ht pos low)
      (massNN (by omega : r ≤ t) ht pos _) (by positivity)
  next => rw [mul_zero]; positivity

theorem tailHS (hs : 100*D ≤ t) (hp : 0 < p)
    (ht : 2*t ≤ Fintype.card X) (pos : (Twist.matrix (Fin t) μ g).PosSemidef)
    (low : (Twist.matrix (Fin t) μ g).trace ≤ 3)
    (law : ∀ j ≤ D, Twist.matrix (Fin j) w id = Twist.matrix (Fin j) μ g ^ p)
    (sym : ∀ x, w x⁻¹ = w x) (b : ℕ) :
    ∑ y, ∑ x, (Twist.matrix (Fin D) (high b w) id y x)^2 ≤ (1/4:ℝ)^(b*p) * 3 := by
  rw [sumSquares (highInv b sym),totalMass _ _ (by omega)]
  have f : (Twist.matrix (Fin t) μ g ^ 1).trace ≤ 3 := by rwa [pow_one]
  rw [totalMass μ g ht] at f
  calc
    _ ≤ ∑ r ∈ range (D+1), (1/4:ℝ)^(b*p) * massAt μ g t r 1 :=
      sum_le_sum fun r hr => compareHigh hs hp ht pos low law b (Nat.le_of_lt_succ (mem_range.mp hr))
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) ?_) f
      intro r hr _
      exact mul_nonneg (Nat.cast_nonneg _) (massNN (Nat.le_of_lt_succ (mem_range.mp hr)) ht pos _)

end Ten.Reload
end

/-!
## Changing the index set of a probability law

Push the mass to the symmetric group, putting zero on permutations
outside the original group. The weights need no symmetry for this
operation.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r : ℕ} {I X : Type*} [Fintype I] [Fintype X]

variable {G : Type*} [Fintype G] (p : Law G) (u : G → Perm X)

def send : Law (Perm X) where
  w y := ∑ i, if u i = y then p.w i else 0
  nn y := sum_nonneg fun i _ => by split;exact p.nn _;exact le_rfl
  total := by rw [sum_comm];simpa using p.total

theorem sendMean (f : Perm X → ℝ) : ∑ g, (send p u).w g * f g = ∑ i, p.w i * f (u i) := by
  simp only [send,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem sendMatrix (I : Type*) :
    Twist.matrix I (send p u).w id = Twist.matrix I p.w u := by
  apply Matrix.ext
  intro y x
  simpa [Twist.matrix] using sendMean p u (fun g => if ∀ i, y i = g (x i) then 1 else 0)

theorem sendSym [Group G] (a : ∀ i, u i⁻¹ = (u i)⁻¹) (h : p.rev = p) (g : Perm X) :
    (send p u).w g⁻¹ = (send p u).w g := by
  refine Fintype.sum_equiv (Equiv.inv G) (fun i => if u i = g⁻¹ then p.w i else 0)
    (fun i => if u i = g then p.w i else 0) fun i => ?_
  have q : p.w i⁻¹ = p.w i := congrArg (fun l : Law G => l.w i) h
  simp only [Equiv.inv_apply,a,q,inv_eq_iff_eq_inv]

theorem sendPower {t : ℕ} [Group G] (a : ∀ i, u i⁻¹ = (u i)⁻¹)
    {q : ℕ} (size : 2*t ≤ Fintype.card X)
    (pos : (Twist.matrix (Fin t) p.gram.w u).PosSemidef)
    (small : (Twist.matrix (Fin t) p.gram.w u).trace ≤ 3)
    (pow : ∀ j, Twist.matrix (Fin j) (p.gram.power q).w u =
      (Twist.matrix (Fin j) p.gram.w u)^q) (hq : 0 < q)
    {D : ℕ} (hs : 100*D ≤ t) (b : ℕ) :
    ∑ y, ∑ x, (Twist.matrix (Fin D) (high b (send (p.gram.power q) u).w) id y x)^2 ≤
      (1/4:ℝ)^(b*q) * 3 :=
  tailHS hs hq size pos small (fun j _ => (sendMatrix _ _ _).trans (pow j))
    (sendSym _ _ a (Law.symPower _ (Law.gramSym p) q)) b

end Ten.Reload
end

/-!
## The trace estimate for the original subgroup

Start with the positive walk given by an independent quotient of a
law supported on any permutation subgroup. No hypothesis on its
individual weights is needed.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X : Type*} [Fintype I] [Fintype X]

variable {n b D q t : ℕ} {H : Subgroup (Perm (Fin n))} (p : Law H)

theorem powChange {Y : Type*} [Fintype Y] (M : Matrix Y Y ℝ) (q : ℕ)
    {d e : DecidableEq Y} : (letI := d; M ^ q) = (letI := e; M ^ q) := by
  obtain rfl := Subsingleton.elim d e
  rfl

theorem oneTrace {K : Type*} [Fintype K] (μ : K → ℝ) (u : K → Perm X) (t : ℕ) :
    Twist.traceAt μ u t 1 = (Twist.matrix (Fin t) μ u).trace := by
  rw [Twist.traceAt,pow_one]

def errorSq {G : Type*} [Fintype G] (ρ : Law G) (u : G → Perm X) (b D : ℕ) :=
  ∑ y, ∑ x, (Twist.matrix (Fin D) (high b (send ρ u).w) id y x)^2

theorem subgroupHS (size : 2*t ≤ n)
    (small : Twist.traceAt p.gram.w (fun g : H => g.val) t 1 ≤ 3)
    (hq : 0 < q) (hs : 100*D ≤ t) (b : ℕ) :
    errorSq (p.gram.power q) (fun g : H => g.val) b D ≤
      (1/4:ℝ)^(b*q) * 3 := by
  rw [oneTrace] at small
  refine sendPower p (fun g : H => g.val) (fun i => rfl) (by simpa using size) (p.op_pos t)
    small ?_ hq hs b
  intro j
  exact (Law.op_power p.gram j q).trans (powChange _ _)

end Ten.Reload
end

#print axioms Ten.Reload.smallMass
#print axioms Ten.Reload.individualPower
#print axioms Ten.Reload.gain
#print axioms Ten.Reload.powerMass
#print axioms Ten.Reload.tailHS
#print axioms Ten.Reload.sendMatrix
#print axioms Ten.Reload.sendPower
#print axioms Ten.Reload.subgroupHS
