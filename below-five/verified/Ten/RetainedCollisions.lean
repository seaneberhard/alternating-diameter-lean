import Ten.TraceOrCycles
import Ten.DyadicPrices
import Ten.VolumeTrace
import Ten.MixedTrace
import Ten.ReloadCost
import Ten.InitialTrace
import Ten.HomomorphismLaw
import Ten.UniformReload
import Ten.UniformSupply
import Ten.TripleSampling

section
/-!
# The regular action on coefficient functions

We first prove the bound on the span of all the tuple tests of order
at most b. The sum need not be direct.
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r m : ℕ} {X : Type*} [Fintype X] {I : Type*} [Fintype I]
    {v w : Perm X → ℝ} {q : ℝ}
def leftAverage (v : Perm X → ℝ) : Module.End ℝ (Perm X → ℝ) where
  toFun f h := ∑ g, v g * f (g⁻¹*h)
  map_add' := by
    intro f h
    funext z
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' := by
    intro a f
    funext z
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem leftAt (v f : Perm X → ℝ) (h : Perm X) :
    leftAverage v f h = ∑ g, v g * f (g⁻¹*h) := rfl

theorem leftSym (sym : ∀ g, v g⁻¹ = v g) :
    Adj (leftAverage v) (leftAverage v) := by
  intro f h
  rw [flip f]
  simp only [pair,leftAt,sum_mul,mul_assoc]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.inv (Perm X)) _ _ fun g => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun x => ?_
  change v g * (f (g⁻¹*x) * h x) = v g⁻¹ * (h ((g⁻¹)⁻¹*(g⁻¹*x)) * f (g⁻¹*x))
  rw [sym,inv_inv,mul_inv_cancel_left,mul_comm (h x)]

omit [Fintype I] in
theorem onTuple (v : Perm X → ℝ) (f : Row I X) (x : I ↪ X) :
    leftAverage v (fun h => f (act h x)) =
    fun h => op v id I f (act h x) := by
  funext h
  rw [leftAt]
  refine sum_congr rfl fun g _ => ?_
  rw [actProd]
  rfl

theorem leftStays {f : Perm X → ℝ} (v : Perm X → ℝ) (hf : f ∈ visible X b) :
    leftAverage v f ∈ visible X b := by
  have e : leftAverage v f = ∑ g : Perm X, v g • (f ∘ Equiv.mulLeft g⁻¹) := by
    funext x
    rw [leftAt,Finset.sum_apply]
    rfl
  rw [e]
  exact (visible X b).sum_mem fun g _ => (visible X b).smul_mem _ (translate _ hf)

end Ten.Reload
end

/-!
## Every iterate contracts the elementary tests
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r m : ℕ} {X : Type*} [Fintype X] {I : Type*} [Fintype I]
    {v w : Perm X → ℝ} {q : ℝ}
theorem onPoint (v : Perm X → ℝ) (x y : Fin r ↪ X) (m : ℕ) :
    (leftAverage v ^ m) (point x y) =
    fun h => (op v id (Fin r) ^ m) (spike y) (act h x) := by
  induction m with
  | zero =>
    simp only [pow_zero,one_apply_eq_self]
    funext g
    simp only [point,spike]
    congr 1
  | succ m ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,onTuple]
    rfl

theorem pointPrice (h : NormAt v (Fin r) q) (hq : 0 ≤ q) (m : ℕ)
    (x y : Fin r ↪ X) (g : Perm X) :
    |(leftAverage v ^ m) (point x y) g| ≤ q^m := by
  rw [onPoint]
  refine (magCoord _ _).trans ((normPow h hq _ _).trans_eq ?_)
  rw [spikeNorm,mul_one]

theorem spanPrice (h : ∀ r ≤ b, NormAt v (Fin r) q) (hq : 0 ≤ q)
    {f : Perm X → ℝ} (hf : f ∈ visible X b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∀ g, |(leftAverage v ^ m) f g| ≤ q^m*C := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    exact ⟨1,zero_le_one,fun m g => by
      rw [mul_one]
      exact pointPrice (h a.1.val (Nat.le_of_lt_succ a.1.isLt)) hq m _ _ g⟩
  | zero =>
    exact ⟨0,le_rfl,fun _ _ => by simp⟩
  | add u w _ _ x y =>
    obtain ⟨A,hA,a⟩ := x
    obtain ⟨B,hB,b⟩ := y
    refine ⟨_,add_nonneg hA hB,fun m g => ?_⟩
    rw [map_add,Pi.add_apply,mul_add]
    exact (abs_add_le _ _).trans (add_le_add (a _ _) (b _ _))
  | smul c f _ x =>
    obtain ⟨A,hA,a⟩ := x
    refine ⟨_,mul_nonneg (abs_nonneg c) hA,fun m g => ?_⟩
    rw [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,mul_left_comm (q^m)]
    exact mul_le_mul_of_nonneg_left (a _ _) (abs_nonneg _)

end Ten.Reload
end

/-!
## A pointwise density estimate on the permutation group
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r m : ℕ} {X : Type*} [Fintype X] {I : Type*} [Fintype I]
    {v w : Perm X → ℝ} {q : ℝ}
theorem leftPrice (sym : ∀ g, v g⁻¹ = v g) (h : ∀ r ≤ b, NormAt v (Fin r) q)
    (hq : 0 ≤ q) {f : Perm X → ℝ} (hf : f ∈ visible X b) :
    E (leftAverage v f) ≤ q^2*E f := by
  obtain ⟨C,_,bound⟩ := spanPrice h hq hf
  refine powerTest (leftSym sym) (sq_nonneg q)
    (show 0 ≤ Fintype.card (Perm X)*C^2 by positivity) fun m => ?_
  have eq : (leftAverage v)^[m] f = (leftAverage v ^ m) f := by
    induction m with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply',ih,pow_succ',mul_apply_eq_comp]
  rw [eq]
  refine (cap _ (bound m)).trans_eq ?_
  rw [mul_pow,← pow_mul,← pow_mul,mul_comm m 2,mul_left_comm]

theorem rowSizeSq (b : ℕ) (g : Perm X) :
    E (Reproduce.row (visible X b) g) = Reproduce.row (visible X b) g g := by
  rw [← self]
  exact Reproduce.sample _ _ (Reproduce.rowMem _ g)

theorem atUnit (sym : ∀ g, v g⁻¹ = v g) (b : ℕ) (g : Perm X) :
    lo b v g = leftAverage v (Reproduce.row (visible X b) g) 1 := by
  rw [lo,Reproduce.projEval,leftAt]
  refine Fintype.sum_equiv (Equiv.inv (Perm X)) _ _ fun h => ?_
  simp only [Equiv.inv_apply,inv_inv,mul_one,sym,mul_comm]

end Ten.Reload
end

/-!
## The norm on all matrix coefficients gives a bound on the signed density
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r m : ℕ} {X : Type*} [Fintype X] {I : Type*} [Fintype I]
    {v w : Perm X → ℝ} {q : ℝ}
theorem projectionCap (sym : ∀ g, v g⁻¹ = v g) (h : ∀ r ≤ b, NormAt v (Fin r) q)
    (hq : 0 ≤ q) (g : Perm X) :
    |lo b v g| ≤ q * Reproduce.row (visible X b) g g := by
  let K := Reproduce.row (visible X b)
  have diag : K 1 1 = K g g := Reproduce.diagonal _ (transitive X b) 1 g
  have e : lo b v g = pair (K 1) (leftAverage v (K g)) := by
    rw [atUnit sym]
    exact (Reproduce.sample _ 1 (leftStays v (Reproduce.rowMem _ g))).symm
  have nn : 0 ≤ K g g := (Ten.SquaresOfRows.nn (K g)).trans_eq (rowSizeSq b g)
  apply le_of_sq_le_sq _ (mul_nonneg hq nn)
  rw [sq_abs,e]
  refine (cs _ _).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (leftPrice sym h hq (Reproduce.rowMem _ g))
    (Ten.SquaresOfRows.nn _))
  change E (K 1)*(q^2*E (K g)) ≤ (q*K g g)^2
  rw [show E (K 1) = K 1 1 from rowSizeSq b 1,
    show E (K g) = K g g from rowSizeSq b g,diag]
  exact le_of_eq (by ring)

theorem regularCap [Nonempty X] (sym : ∀ g, v g⁻¹ = v g)
    (h : ∀ r ≤ b, NormAt v (Fin r) q) (hq : 0 ≤ q) (g : Perm X) :
    (Fintype.card (Perm X):ℝ)*|lo b v g| ≤ q*(((b:ℝ)+1)*((Fintype.card X:ℝ)^b)^2) := by
  apply le_trans (mul_le_mul_of_nonneg_left (projectionCap sym h hq g) (Nat.cast_nonneg _))
  rw [mul_left_comm,Reproduce.scaled _ (transitive X b)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast rank X b) hq

end Ten.Reload
end

#print axioms Ten.Reload.leftSym
#print axioms Ten.Reload.onTuple
#print axioms Ten.Reload.leftStays
#print axioms Ten.Reload.onPoint
#print axioms Ten.Reload.pointPrice
#print axioms Ten.Reload.spanPrice
#print axioms Ten.Reload.leftPrice
#print axioms Ten.Reload.rowSizeSq
#print axioms Ten.Reload.atUnit
#print axioms Ten.Reload.projectionCap
#print axioms Ten.Reload.regularCap
end

section
/-!
# Differences of consecutive test projections
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r m : ℕ} {X : Type*} [Fintype X] {I : Type*} [Fintype I]
    {v w : Perm X → ℝ} {q : ℝ}
omit [Fintype X] in
theorem visibleMono (h : r ≤ b) : visible X r ≤ visible X b := by
  apply Submodule.span_le.mpr
  rintro f ⟨a,rfl⟩
  exact pointMem _ _ ((Nat.le_of_lt_succ a.1.isLt).trans h)

omit [Fintype X] in
theorem visibleBase {f : Perm X → ℝ} (h : f ∈ visible X 0) (g z : Perm X) :
    f g = f z := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨i,x,y⟩,rfl⟩ := hf
    have e : i = (0 : Fin 1) := by apply Fin.ext; omega
    subst i
    change point x y g = point x y z
    have eq : act g x = act z x := by ext i; exact Fin.elim0 i
    simp only [point,eq]
  | zero => rfl
  | add _ _ _ _ hu hv => simp only [Pi.add_apply,hu,hv]
  | smul _ _ _ hu => simp only [Pi.smul_apply,hu]

theorem loBase (tot : ∑ g, w g = 1) (z : Perm X) :
    (Fintype.card (Perm X):ℝ) * lo 0 w z = 1 := by
  let x : Fin 0 ↪ X := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  have a := highPoint w x x le_rfl
  have c (g : Perm X) : point x x g = 1 := by
    rw [point,ite_eq_left]
    ext i
    exact Fin.elim0 i
  have eq (g : Perm X) : lo 0 w g = lo 0 w z := visibleBase (loMem _ _) _ _
  simp only [c,mul_one,sum_sub_distrib,tot,eq,sum_const,card_univ,nsmul_eq_mul] at a
  exact (sub_eq_zero.mp a).symm

theorem loDiff (w : Perm X → ℝ) (le : r ≤ b) (g : Perm X) :
    lo b (high r w) g = lo b w g - lo r w g := by
  have hv := (visibleMono le) (loMem r w)
  have e : Reproduce.proj (visible X b) (lo r w) g = lo r w g :=
    Reproduce.sample _ g hv
  rw [high,lo,map_sub,Pi.sub_apply,e]
  rfl

end Ten.Reload
end

/-!
## The contribution from a single degree
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r m : ℕ} {X : Type*} [Fintype X] {I : Type*} [Fintype I]
    {v w : Perm X → ℝ} {q : ℝ}
theorem throughLevel (hr : 0 < r) (hq : 0 ≤ q)
    (h : PureAt w (Fin r) q) (i : ℕ) (hi : i ≤ r) :
    NormAt (high (r-1) w) (Fin i) q := by
  rcases hi.eq_or_lt with rfl|lt
  · exact isolated w hr hq h
  intro f
  rw [op_matrix,lowVanish w (by omega : i ≤ r-1),map_zero,LinearMap.zero_apply]
  simpa [mag,E] using mul_nonneg hq (magNN f)

theorem increment [Nonempty X] (sym : ∀ g, w g⁻¹ = w g)
    (hq : 0 ≤ q) (h : PureAt w (Fin (r+1)) q) (g : Perm X) :
    |(Fintype.card (Perm X):ℝ)*lo (r+1) w g - (Fintype.card (Perm X):ℝ)*lo r w g| ≤
    q*(((↑(r+1:ℕ):ℝ)+1)*((Fintype.card X:ℝ)^(r+1))^2) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),← loDiff w (Nat.le_succ r)]
  exact regularCap (highInv _ sym) (throughLevel (Nat.succ_pos r) hq h) hq g

end Ten.Reload
end

/-!
## Summing the estimates for the consecutive differences
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r m : ℕ} {X : Type*} [Fintype X] {I : Type*} [Fintype I]
    {v w : Perm X → ℝ} {q : ℝ}
def testRate (n : ℝ) (m : ℕ) := oldRate m*n^2

theorem incPrice {n : ℝ} (hn : 1 ≤ n) (hr : (r:ℝ) ≤ n) (pos : 0 < r)
    (small : testRate n m ≤ 1) :
    oldRate m ^ r * (((r:ℝ)+1)*(n^r)^2) ≤ (n+1)*testRate n m := by
  have x : 0 ≤ testRate n m := mul_nonneg oldRateNN (sq_nonneg _)
  rw [mul_left_comm,← pow_mul, Nat.mul_comm, pow_mul,← mul_pow]
  exact mul_le_mul (by gcongr) (pow_le_of_le_one x small pos.ne')
    (pow_nonneg x _) (by positivity)

theorem together [Nonempty X] (sym : ∀ g, w g⁻¹ = w g)
    (tot : ∑ g, w g = 1) (rb : b ≤ Fintype.card X)
    (h : ∀ r, 0 < r → r ≤ b → PureAt w (Fin r) (oldRate m ^ r))
    (small : testRate (Fintype.card X) m ≤ 1) (g : Perm X) :
    |(Fintype.card (Perm X):ℝ)*lo b w g - 1| ≤
      b*(((Fintype.card X:ℝ)+1)*testRate (Fintype.card X) m) := by
  induction b with
  | zero => simp [loBase tot]
  | succ b ih =>
    have nn : 1 ≤ (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos (α:=X)
    have inc := increment sym (pow_nonneg oldRateNN _) (h _ (Nat.succ_pos b) le_rfl) g
    have p := inc.trans (incPrice nn (Nat.cast_le.mpr rb) (Nat.succ_pos b) small)
    have earlier := ih (by omega) (fun r pos le => h r pos (by omega))
    rw [Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ ((Fintype.card (Perm X):ℝ)*lo b w g) _).trans ?_
    exact (add_le_add p earlier).trans_eq (add_comm _ _)

end Ten.Reload
end

#print axioms Ten.Reload.visibleMono
#print axioms Ten.Reload.visibleBase
#print axioms Ten.Reload.loBase
#print axioms Ten.Reload.loDiff
#print axioms Ten.Reload.throughLevel
#print axioms Ten.Reload.increment
#print axioms Ten.Reload.incPrice
#print axioms Ten.Reload.together
end

section
/-!
# How many permutations send one given tuple to another
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r m : ℕ} {X : Type*} [Fintype X] {I : Type*} [Fintype I]
    {v w : Perm X → ℝ} {q : ℝ}
theorem sameNumber (x y z : Fin r ↪ X) :
    ∑ g : Perm X, point x y g = ∑ g : Perm X, point x z g := by
  let t := selectMove y z
  have e : act t y = z := Function.Embedding.ext (selectAt y z)
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => ?_
  have h : act (t*g) x = z ↔ act g x = y := by
    rw [actProd,← e]
    exact (act t).injective.eq_iff
  simp only [point,Equiv.coe_mulLeft,h]

theorem pointScale (x y : Fin r ↪ X) :
    (Fintype.card (Fin r ↪ X):ℝ) * (∑ g : Perm X, point x y g) =
      (Fintype.card (Perm X):ℝ) := by
  calc
    _ = ∑ z : Fin r ↪ X, ∑ g : Perm X, point x z g := by
      have h := sum_congr (s₁:=univ) (f:=fun _ => ∑ g, point x y g)
        (g:=fun z => ∑ g, point x z g) rfl (fun z _ => sameNumber x y z)
      simpa only [sum_const,card_univ,nsmul_eq_mul] using h
    _ = _ := by
      rw [sum_comm]
      simp [point]

theorem entry (w : Perm X → ℝ) (x y : Fin r ↪ X) :
    Twist.matrix (Fin r) w id y x = ∑ g, w g * point x y g := by
  simp [Twist.matrix,pointForm,point]

theorem sameEntry (w : Perm X → ℝ) (x y : Fin r ↪ X) (h : r ≤ b) :
    Twist.matrix (Fin r) w id y x = ∑ g, lo b w g * point x y g := by
  rw [entry]
  have eq := highPoint w x y h
  rw [← sub_eq_zero,← sum_sub_distrib]
  simpa only [sub_mul] using eq

end Ten.Reload
end

/-!
## A relative error bound for arbitrary starting and ending tuples
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r m : ℕ} {X : Type*} [Fintype X] {I : Type*} [Fintype I]
    {v w : Perm X → ℝ} {q : ℝ}
theorem fromDensity (x y : Fin r ↪ X) (le : r ≤ b)
    (h : ∀ g, |(Fintype.card (Perm X):ℝ)*lo b w g - 1| ≤ q) :
    |(Fintype.card (Fin r ↪ X):ℝ)*Twist.matrix (Fin r) w id y x - 1| ≤ q := by
  let N := (Fintype.card (Perm X):ℝ)
  let M := (Fintype.card (Fin r ↪ X):ℝ)
  have eq : M * (∑ g, point x y g) = N := pointScale x y
  have e : N * (∑ g, lo b w g * point x y g) - ∑ g, point x y g =
      ∑ g, (N * lo b w g - 1) * point x y g := by
    simp only [mul_sum,sub_mul,one_mul,sum_sub_distrib,mul_assoc]
  have k : |N * (∑ g, lo b w g * point x y g) - ∑ g, point x y g| ≤
      q * ∑ g, point x y g := by
    rw [e,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ => ?_)
    have nn : 0 ≤ point x y g := by unfold point; split <;> norm_num
    rw [abs_mul,abs_of_nonneg nn]
    exact mul_le_mul_of_nonneg_right (h g) nn
  have mn : 0 ≤ M := Nat.cast_nonneg _
  have np : 0 < N := by unfold N; positivity
  rw [sameEntry w x y le]
  let A := ∑ g, lo b w g * point x y g
  have e1 : N * (M * A - 1) = M * (N * A - ∑ g, point x y g) := by
    rw [mul_sub,mul_sub,mul_one,eq]
    ring
  have e2 : N * q = M * (q * ∑ g, point x y g) := by
    rw [mul_left_comm,eq,mul_comm]
  change |M * A - 1| ≤ q
  apply le_of_mul_le_mul_left _ np
  rw [e2]
  calc
    _ = |N * (M * A - 1)| := by rw [abs_mul,abs_of_pos np]
    _ = M * |N * A - ∑ g, point x y g| := by rw [e1,abs_mul,abs_of_nonneg mn]
    _ ≤ _ := mul_le_mul_of_nonneg_left k mn

theorem exactRate [Nonempty X] (sym : ∀ g, w g⁻¹ = w g) (tot : ∑ g, w g = 1)
    (rb : b ≤ Fintype.card X)
    (h : ∀ r, 0 < r → r ≤ b → PureAt w (Fin r) (oldRate m ^ r))
    (small : testRate (Fintype.card X) m ≤ 1)
    (x y : Fin r ↪ X) (le : r ≤ b) :
    |(Fintype.card (Fin r ↪ X):ℝ)*Twist.matrix (Fin r) w id y x - 1| ≤
      b*(((Fintype.card X:ℝ)+1)*testRate (Fintype.card X) m) :=
  fromDensity x y le (together sym tot rb h small)

end Ten.Reload
end

#print axioms Ten.Reload.sameNumber
#print axioms Ten.Reload.pointScale
#print axioms Ten.Reload.entry
#print axioms Ten.Reload.sameEntry
#print axioms Ten.Reload.fromDensity
#print axioms Ten.Reload.exactRate
end

section
/-!
# A logarithmic number of powers for an arbitrary polynomial relative precision
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r m : ℕ} {X : Type*} [Fintype X] {I : Type*} [Fintype I]
    {v w : Perm X → ℝ} {q : ℝ}
variable {A n t : ℕ}
def runs (n A : ℕ) := (A+6)*digits n

theorem runsPos (n A : ℕ) : 0 < runs n A := by
  unfold runs digits
  positivity

theorem testPrice (n A : ℕ) :
    Binary (testRate n (runs n A)) ((1 - (runs n A:ℤ)) + (digits n:ℤ)*2) := by
  simpa only [testRate, oldRate, Nat.cast_ofNat, sub_eq_add_neg] using
    (binaryTwo.times (binaryHalf (runs n A))).times ((binaryNat (covers n)).pow 2)

theorem testBelow (n A : ℕ) : testRate n (runs n A) ≤ 1 := by
  apply (testPrice n A).stop
  unfold runs digits
  push_cast
  nlinarith [Int.natCast_nonneg A,Int.natCast_nonneg (Nat.log 2 n)]

theorem priceBelow (h : b ≤ n) (A : ℕ) :
    (n:ℝ)^A * (b*(((n:ℝ)+1)*testRate n (runs n A))) ≤ 1 := by
  have nd := binaryNat (covers n)
  have one := binaryOne.weaken (Int.natCast_nonneg (digits n))
  apply ((nd.pow A).times ((binaryNat (h.trans (covers n))).times
    ((nd.sum one).times (testPrice n A)))).stop
  unfold runs digits
  push_cast
  nlinarith [Int.natCast_nonneg (Nat.log 2 n)]

end Ten.Reload
end

/-!
## From a single trace estimate to polynomial accuracy for all shorter tuples
-/

open Equiv Finset Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {b r m : ℕ} {X : Type*} [Fintype X] {I : Type*} [Fintype I]
    {v w : Perm X → ℝ} {q : ℝ}
variable {A n t : ℕ}
variable {H : Type*} [Fintype H] [Group H] (P : Law H) (u : H → Perm X)

theorem sharpEntry [Nonempty X] (sym : ∀ i, u i⁻¹ = (u i)⁻¹)
    (rb : b ≤ Fintype.card X) (A : ℕ)
    (h : ∀ r, 0 < r → r ≤ b →
      PureAt (pushed (P.gram.power (runs (Fintype.card X) A)) u) (Fin r)
        (oldRate (runs (Fintype.card X) A) ^ r))
    (x y : Fin r ↪ X) (le : r ≤ b) :
    (Fintype.card X:ℝ)^A * |(Fintype.card (Fin r ↪ X):ℝ)*
      Twist.matrix (Fin r) (P.gram.power (runs (Fintype.card X) A)).w u y x - 1| ≤ 1 := by
  rw [← pushedMatrix]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (priceBelow rb A)
  exact exactRate (sendSym _ _ sym (Law.symPower _ (Law.gramSym P) _))
    (pushedTotal _ _) rb h (testBelow _ _) x y le

theorem relativePower {L : Subgroup (Perm (Fin n))} (Q : Law L)
    (hn : 0 < n) (ht : 2*t ≤ n) (low : Twist.traceAt Q.gram.w (fun g : L => g.val) t 1 ≤ 3)
    (A : ℕ) (x y : Fin r ↪ Fin n) (le : 100*r ≤ t) :
    (n:ℝ)^A * |(Fintype.card (Fin r ↪ Fin n):ℝ)*
      Twist.matrix (Fin r) (Q.gram.power (runs n A)).w (fun g : L => g.val) y x - 1| ≤ 1 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have l : r ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have h (j : ℕ) (hj : 0 < j) (jr : j ≤ r) :=
    oldRateSub Q ht low (runsPos (Fintype.card (Fin n)) A) hj (by omega)
  simpa only [Fintype.card_fin] using
    sharpEntry Q (fun g : L => g.val) (fun _ => rfl) l A h x y le_rfl

end Ten.Reload
end

/-!
## A symmetric law with a relative error and a mean-square cost
-/

open Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {A b r t n : ℕ} {L : Subgroup (Perm (Fin n))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Acting L E} {ξ : E} {W v : ℝ} {p : Law L}
def Precise (p : Law L) (A b : ℕ) : Prop :=
  ∀ r ≤ b, ∀ x y, (n:ℝ)^A * |(n.descFactorial r:ℝ)*p.op r y x - 1| ≤ 1

theorem fromTrace (h : AtTrace ρ ξ t W) (hn : 0 < n) (ht : t ≤ n)
    (le : 100*b ≤ t) (hb : 200*b ≤ n) (A : ℕ) :
    ∃ p : Law L, p.rev = p ∧ Precise p A b ∧ ρ.rmsSq ξ p ≤ 2*runs n A*W := by
  obtain ⟨Q,tr,cost⟩ := h.shorter le ht
  refine ⟨Q.gram.power (runs n A),Law.symPower _ (Law.gramSym Q) _,?_,
    (rmsSteps ρ ξ Q _).trans (mul_le_mul_of_nonneg_left cost (by positivity))⟩
  intro r hr x y
  have a := relativePower Q hn (show 2*(100*b) ≤ n by omega)
    (tr.trans (by norm_num)) A x y (by omega)
  simpa only [Fintype.card_embedding_eq,Fintype.card_fin,Law.op] using a

theorem fromHeight (h : Reached ρ ξ v W) (hn : 0 < n)
    (le : 100*(b:ℝ) ≤ (n:ℝ)^v) (hb : 200*b ≤ n) (A : ℕ) :
    ∃ p : Law L, p.rev = p ∧ Precise p A b ∧ ρ.rmsSq ξ p ≤ 2*runs n A*W := by
  obtain ⟨t,lo,hi,tr⟩ := h
  exact fromTrace tr hn hi (by exact_mod_cast le.trans lo) hb A

theorem Precise.entry (h : Precise p A b) (hn : 0 < n) (bn : b ≤ n) (le : r ≤ b)
    (x y : Fin r ↪ Fin n) :
    (1-1/(n:ℝ)^A)/(n.descFactorial r:ℝ) ≤ p.op r y x ∧
      p.op r y x ≤ (1+1/(n:ℝ)^A)/(n.descFactorial r:ℝ) := by
  have pos : (0:ℝ) < n.descFactorial r := by exact_mod_cast Nat.descFactorial_pos.mpr (le.trans bn)
  have a := h r le x y
  rw [mul_comm] at a
  obtain ⟨l,u⟩ := abs_le.mp ((le_div_iff₀ (by positivity : (0:ℝ) < n^A)).mpr a)
  rw [div_le_iff₀ pos,le_div_iff₀ pos,mul_comm]
  constructor <;> linarith only [l,u]

end Ten.Reload
end

#print axioms Ten.Reload.runsPos
#print axioms Ten.Reload.testPrice
#print axioms Ten.Reload.testBelow
#print axioms Ten.Reload.priceBelow
#print axioms Ten.Reload.sharpEntry
#print axioms Ten.Reload.relativePower
#print axioms Ten.Reload.fromTrace
#print axioms Ten.Reload.fromHeight
#print axioms Ten.Reload.Precise.entry
end

section
/-!
# Trace and cost may be measured on different groups
-/

open Equiv Finset Ten.Interval Ten.Harmonic Ten.SquaresOfRows Real
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n t d j b A : ℕ} {G I E : Type*} [Fintype I] [Nonempty I]
    [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Subgroup (Perm (Fin n))}
    (φ : G →* L) (ρ : Acting G E) (ξ : E) {R W : ℝ}
def Holds (t : ℕ) (W : ℝ) :=
  ∃ p : Law G, Twist.traceAt (p.map φ).gram.w (fun g : L => g.val) t 1 ≤ 2 ∧
    ρ.rmsSq ξ p.gram ≤ W

theorem mapSample (u : I → G) : (sample u).map φ = sample (φ ∘ u) := by
  apply Coupon.meanExt
  intro f
  rw [Law.mapMean,sampled,sampled]
  rfl

theorem mapMixed (u : I → G) (p : Law G) :
    (mixedLaw u p).map φ = mixedLaw (φ ∘ u) (p.map φ) := by
  rw [mixedLaw,Law.mapProd,mapSample,mixedLaw]

variable {φ ρ ξ}

theorem Holds.increase (h : Holds φ ρ ξ t W) (le : W ≤ R) : Holds φ ρ ξ t R := by
  obtain ⟨P,tr,e⟩ := h
  exact ⟨P,tr,e.trans le⟩

theorem Holds.nonneg (h : Holds φ ρ ξ t W) : 0 ≤ W := by
  obtain ⟨P,_,e⟩ := h
  exact (sum_nonneg fun g _ => mul_nonneg (P.gram.nn g) (sq_nonneg _)).trans e

theorem Holds.shorten (h : Holds φ ρ ξ t W) (le : j ≤ t) (cap : t ≤ n) :
    Holds φ ρ ξ j W := by
  obtain ⟨p,tr,e⟩ := h
  have c : t ≤ Fintype.card (Fin n) := by simpa using cap
  exact ⟨p,(Twist.trace_length _ _ le c ((p.map φ).op_pos t) _).trans tr,e⟩

theorem Holds.precision (h : Holds φ ρ ξ t W) (hn : 0 < n) (ht : t ≤ n)
    (le : 100*b ≤ t) (hb : 200*b ≤ n) (A : ℕ) :
    ∃ p : Law G, p.rev = p ∧ Precise (p.map φ) A b ∧ ρ.rmsSq ξ p ≤ 2*runs n A*W := by
  obtain ⟨Q,tr,cost⟩ := h.shorten le ht
  refine ⟨Q.gram.power (runs n A),Law.symPower _ (Law.gramSym Q) _,?_,
    (rmsSteps ρ ξ Q _).trans (mul_le_mul_of_nonneg_left cost (by positivity))⟩
  rw [Law.mapPower,Law.mapGram]
  intro r hr x y
  have a := relativePower (Q.map φ) hn (show 2*(100*b) ≤ n by omega)
    (tr.trans (by norm_num)) A x y (by omega)
  simpa only [Fintype.card_embedding_eq,Fintype.card_fin,Law.op] using a

end Ten.Reload
end

/-!
## Applying the volume estimate to a nonfaithful action
-/

open Equiv Finset Ten.Interval Ten.Harmonic Ten.SquaresOfRows Real
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n t d j b A : ℕ} {G I E : Type*} [Fintype I] [Nonempty I]
    [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Subgroup (Perm (Fin n))}
    (φ : G →* L) (ρ : Acting G E) (ξ : E) {R W : ℝ}
variable {φ ρ ξ}

theorem Holds.reload (start : Holds φ ρ ξ t W) (hn : 4 ≤ n)
    (base : (1000*log n)^2 ≤ t)
    (td : t ≤ d) (small : 1000*d ≤ n) (few : 2*d^2 ≤ n)
    (rms : R^2 ≤ W)
    (u : I → G) (close : ∀ i, (ρ.gauge ξ).dist (u i) ≤ R)
    (moves : ∀ i j, i ≠ j → 100*agreeCount (φ (u i)).val (φ (u j)).val ≤ 55*n)
    (volume : (n:ℝ)^(3*d) ≤ Fintype.card I) :
    Holds φ ρ ξ d (overhead n t d * W) := by
  let _ : NeZero n := ⟨by omega⟩
  have height := initialSize hn base
  have s := fitSetup (by omega : 2 ≤ n) (covers n) (Nat.succ_pos _) height td (by omega)
  have c := s.verify volume small few blockFits
  let p := oldTime (digits n)
  let m := newTime d (blockCount (digits n) t)
  obtain ⟨P,tr,old⟩ := start
  refine ⟨(mixedLaw u (P.gram.power p)).halfLaw m,?_,?_⟩
  · rw [← Law.mapGram,Law.halfGram,Law.mapPower,Law.powerTrace,
      Law.mapGram,mapMixed,Law.mapPower,Law.mapGram]
    exact reused (P.map φ) (φ ∘ u) (by omega) (tr.trans (by norm_num)) moves c
  · rw [Law.halfGram]
    exact (newCost ρ ξ P u close old p m).trans ((stepBound s height rms).trans
      (mul_le_mul_of_nonneg_right (priceLog hn) ((sq_nonneg _).trans rms)))

end Ten.Reload
end

#print axioms Ten.Reload.mapSample
#print axioms Ten.Reload.mapMixed
#print axioms Ten.Reload.Holds.increase
#print axioms Ten.Reload.Holds.nonneg
#print axioms Ten.Reload.Holds.shorten
#print axioms Ten.Reload.Holds.precision
#print axioms Ten.Reload.Holds.reload
end

section
/-!
# Short separated permutations supplied independently at every length
-/

open Equiv Finset Ten.Interval Ten.Harmonic Ten.SquaresOfRows Real Filter
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n t d j b A : ℕ} {G I E : Type*} [Fintype I] [Nonempty I]
    [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Subgroup (Perm (Fin n))}
    (φ : G →* L) (ρ : Acting G E) (ξ : E) {R W : ℝ}
variable {F k s D : ℕ} {Z : ℝ}
def Rich (d : ℕ) (Z : ℝ) : Prop :=
  ∃ V : Finset G, ∃ R : ℝ, R^2 ≤ d*Z ∧
    (∀ g ∈ V, (ρ.gauge ξ).dist g ≤ R) ∧
    (∀ g ∈ V, ∀ h ∈ V, g ≠ h → 100*agreeCount (φ g).val (φ h).val ≤ 55*n) ∧
    (n:ℝ)^(3*d) ≤ V.card

def rung (s D F j : ℕ) := min D (s*F^j)
def price (n : ℕ) : ℝ := 10^13*(log n)^5

theorem priceOne (hn : 4 ≤ n) : 1 ≤ price n := by
  have h := one_le_pow₀ (highLog hn) (n:=5)
  unfold price
  linarith only [h]

theorem levelLow (sd : s ≤ D) (f : 1 ≤ F) : s ≤ rung s D F j :=
  le_min sd (Nat.le_mul_of_pos_right _ (pow_pos f _))

theorem levelTop : rung s D F j ≤ D := min_le_left _ _

theorem levelStep (f : 1 ≤ F) : rung s D F j ≤ rung s D F (j+1) := by
  unfold rung
  rw [pow_succ,← mul_assoc]
  exact min_le_min le_rfl (Nat.le_mul_of_pos_right _ f)

theorem levelRatio (f : 1 ≤ F) : rung s D F (j+1) ≤ rung s D F j * F := by
  unfold rung
  rw [pow_succ,← mul_assoc]
  rcases le_total D (s*F^j) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (Nat.le_mul_of_pos_right _ f)
  rw [min_eq_right h]
  exact min_le_right _ _

theorem levelEnd (hs : 1 ≤ s) (dn : D ≤ n) (reach : n ≤ F^k) : rung s D F k = D :=
  min_eq_left (dn.trans (reach.trans (Nat.le_mul_of_pos_left _ hs)))

end Ten.Reload
end

/-!
## Paying for the next independent family out of the current budget
-/

open Equiv Finset Ten.Interval Ten.Harmonic Ten.SquaresOfRows Real Filter
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n t d j b A : ℕ} {G I E : Type*} [Fintype I] [Nonempty I]
    [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Subgroup (Perm (Fin n))}
    (φ : G →* L) (ρ : Acting G E) (ξ : E) {R W : ℝ}
variable {F k s D : ℕ} {Z : ℝ}
def allocation (n F j t : ℕ) (Z : ℝ) : ℝ := t*Z*F*(price n)^j

theorem reserve (hn : 4 ≤ n) (le : d ≤ t*F) (hz : 0 ≤ Z) (j : ℕ) :
    d*Z ≤ allocation n F j t Z := by
  have lt : (d:ℝ) ≤ t*(F:ℝ) := by exact_mod_cast le
  refine (mul_le_mul_of_nonneg_right lt hz).trans ?_
  rw [mul_right_comm,allocation]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (priceOne hn))

theorem renew (ht : 1 ≤ t) :
    overhead n t d * allocation n F j t Z = allocation n F (j+1) d Z := by
  have a : 0 < (t:ℝ) := by exact_mod_cast ht
  unfold overhead allocation price
  rw [pow_succ]
  field_simp
  ring

variable {φ ρ ξ}

theorem Rich.increase (h : Rich φ ρ ξ d Z) (le : d*Z ≤ W)
    (start : Holds φ ρ ξ t W) (hn : 4 ≤ n) (base : (1000*log n)^2 ≤ t)
    (td : t ≤ d) (small : 1000*d ≤ n) (few : 2*d^2 ≤ n) :
    Holds φ ρ ξ d (overhead n t d * W) := by
  obtain ⟨V,R,cost,close,moves,vol⟩ := h
  have pos : 0 < (V.card:ℝ) := lt_of_lt_of_le (by positivity) vol
  let _ : Nonempty ↥V := (card_pos.mp (Nat.cast_pos.mp pos)).to_subtype
  refine start.reload hn base td small few (cost.trans le) (fun i : ↥V => i.val)
    (fun i => close _ i.property) ?_ ?_
  · exact fun i j ne => moves _ i.property _ j.property (fun e => ne (Subtype.ext e))
  simpa using vol

end Ten.Reload
end

/-!
## Repeated use of the separated family with a single factor of the mesh ratio
-/

open Equiv Finset Ten.Interval Ten.Harmonic Ten.SquaresOfRows Real Filter
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n t d j b A : ℕ} {G I E : Type*} [Fintype I] [Nonempty I]
    [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Subgroup (Perm (Fin n))}
    (φ : G →* L) (ρ : Acting G E) (ξ : E) {R W : ℝ}
variable {F k s D : ℕ} {Z : ℝ}
variable {φ ρ ξ}

theorem climb (hn : 4 ≤ n) (base : (1000*log n)^2 ≤ s)
    (hs : 1 ≤ s) (sd : s ≤ D) (small : 1000*D ≤ n) (few : 2*D^2 ≤ n)
    (hz : 0 ≤ Z) (start : Holds φ ρ ξ s (s*Z))
    (supply : ∀ d, s ≤ d → d ≤ D → Rich φ ρ ξ d Z)
    (hf : 1 ≤ F) (j : ℕ) :
    Holds φ ρ ξ (rung s D F j) (allocation n F j (rung s D F j) Z) := by
  induction j with
  | zero =>
    rw [show rung s D F 0 = s by simp [rung,min_eq_right sd]]
    exact start.increase (reserve hn (Nat.le_mul_of_pos_right _ hf) hz 0)
  | succ j ih =>
    have lt : s ≤ rung s D F j := levelLow sd hf
    have next : s ≤ rung s D F (j+1) := levelLow sd hf
    have top : rung s D F (j+1) ≤ D := levelTop
    rw [← renew (hs.trans lt)]
    exact (supply _ next top).increase (reserve hn (levelRatio hf) hz j) ih hn
      (base.trans (by exact_mod_cast lt)) (levelStep hf)
      ((Nat.mul_le_mul_left _ top).trans small)
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left top _)).trans few)

theorem precisionAtTop (hn : 4 ≤ n) (base : (1000*log n)^2 ≤ s)
    (hs : 1 ≤ s) (sd : s ≤ D) (small : 1000*D ≤ n) (few : 2*D^2 ≤ n)
    (hz : 0 ≤ Z) (start : Holds φ ρ ξ s (s*Z))
    (supply : ∀ d, s ≤ d → d ≤ D → Rich φ ρ ξ d Z)
    (hf : 1 ≤ F) (reach : n ≤ F^k) (hb : 100*b ≤ D) (A : ℕ) :
    ∃ p : Law G, p.rev = p ∧ Precise (p.map φ) A b ∧
      ρ.rmsSq ξ p ≤ 2*runs n A*allocation n F k D Z := by
  have e := climb hn base hs sd small few hz start supply hf k
  rw [levelEnd hs (show D ≤ n by omega) reach] at e
  exact e.precision (by omega) (by omega) hb (by omega) A

end Ten.Reload
end

#print axioms Ten.Reload.priceOne
#print axioms Ten.Reload.levelLow
#print axioms Ten.Reload.levelTop
#print axioms Ten.Reload.levelStep
#print axioms Ten.Reload.levelRatio
#print axioms Ten.Reload.levelEnd
#print axioms Ten.Reload.reserve
#print axioms Ten.Reload.renew
#print axioms Ten.Reload.Rich.increase
#print axioms Ten.Reload.climb
#print axioms Ten.Reload.precisionAtTop
end

section
/-!
# A fixed number of steps and a small ratio between successive tuple lengths
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n F k A : ℕ} {ε : ℝ}
def ratio (n k : ℕ) : ℕ := ⌈(n:ℝ)^(1/(k:ℝ))⌉₊

theorem positiveRatio (hn : 1 ≤ n) (k : ℕ) : 1 ≤ ratio n k := by
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_one]
  exact (one_le_rpow (by exact_mod_cast hn) (by positivity : (0:ℝ) ≤ 1/(k:ℝ))).trans
    (Nat.le_ceil _)

theorem fullRatio (n : ℕ) (hk : 0 < k) : n ≤ ratio n k ^ k := by
  have h := pow_le_pow_left₀ (rpow_nonneg (Nat.cast_nonneg n) (1/(k:ℝ)))
    (Nat.le_ceil _) k
  rw [← rpow_mul_natCast (Nat.cast_nonneg n),div_mul_cancel₀ _ (by positivity),rpow_one] at h
  exact_mod_cast h

theorem smallRatio (le : 1/(k:ℝ) < ε) :
    ∀ᶠ n : ℕ in atTop, (ratio n k:ℝ) ≤ (n:ℝ)^ε := by
  filter_upwards [shiftPower le 2,eventually_ge_atTop 1] with n price hn
  have a : 1 ≤ (n:ℝ)^(1/(k:ℝ)) := one_le_rpow (by exact_mod_cast hn) (by positivity)
  have b := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ (n:ℝ)^(1/(k:ℝ)))
  unfold ratio
  linarith only [price,a,b]

theorem auxiliaryPrice (A k : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 2*(runs n A:ℝ)*(price n)^k ≤ (n:ℝ)^ε := by
  filter_upwards [polylog he (6*((A:ℝ)+6)*(10^13)^k) (5*k+1),
    eventually_ge_atTop 4] with n b hn
  have h : 0 ≤ price n := zero_le_one.trans (priceOne hn)
  have le : (runs n A:ℝ) ≤ ((A:ℝ)+6)*(3*log n) := by
    unfold runs
    push_cast
    exact mul_le_mul_of_nonneg_left (digitsLe hn) (by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (by norm_num : (0:ℝ) ≤ 2)) (pow_nonneg h k)).trans ?_
  refine le_trans (le_of_eq ?_) b
  rw [price,mul_pow,pow_succ _ (5*k),pow_mul]
  ring

end Ten.Reload
end

/-!
## Choice of the fixed number of steps
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n F k A : ℕ} {ε : ℝ}
theorem chooseRatio (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ k F : ℕ, 1 ≤ F ∧ n ≤ F^k ∧
      2*(runs n A:ℝ)*price n^k*F ≤ (n:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(ε/2))
  have pk : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have e : 1/(k:ℝ) < ε/2 := by
    rw [div_lt_iff₀ (half_pos he),mul_comm] at hk
    exact (div_lt_iff₀ pk).mpr hk
  filter_upwards [smallRatio e,auxiliaryPrice A k (half_pos he),eventually_ge_atTop 1]
    with n low cost hn
  refine ⟨k,ratio n k,positiveRatio hn k,fullRatio n (by exact_mod_cast pk),?_⟩
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  exact (mul_le_mul cost low (Nat.cast_nonneg _) (by positivity)).trans_eq
    (by rw [← rpow_add pos,add_halves])

end Ten.Reload
end

/-!
## Polynomial accuracy at cost proportional to the final tuple length in mean square

The group action on the letters may have a kernel. The input family at each
intermediate length is supplied independently, with a radius proportional to
the square root of that length. Uniformity is over the finite groups, actions,
inner product spaces, starting and ending lengths, and the squared cost Z.
-/

open Equiv Finset Ten.Interval Ten.Harmonic Ten.SquaresOfRows Real Filter
open scoped Classical
noncomputable section
namespace Ten.Reload


universe u z
variable {ε : ℝ}

theorem precisionByGrowth (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} [Group G] [Fintype G]
      {L : Subgroup (Perm (Fin n))} {E : Type z}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : G →* L) (ρ : Acting G E) (ξ : E) {s D b : ℕ} {Z : ℝ},
      (1000*log n)^2 ≤ s → 1 ≤ s → s ≤ D → 1000*D ≤ n → 2*D^2 ≤ n →
      0 ≤ Z → Holds φ ρ ξ s (s*Z) →
      (∀ d, s ≤ d → d ≤ D → Rich φ ρ ξ d Z) → 100*b ≤ D →
      ∃ p : Law G, p.rev = p ∧ Precise (p.map φ) A b ∧
        ρ.rmsSq ξ p ≤ D*Z*(n:ℝ)^ε := by
  filter_upwards [chooseRatio A he,eventually_ge_atTop 4] with n mesh hn
  intro G _ _ L E _ _ φ ρ ξ s D b Z base hs sd small few hz start supply hb
  obtain ⟨k,F,hf,reach,fit⟩ := mesh
  obtain ⟨P,sym,precise,bound⟩ :=
    precisionAtTop hn base hs sd small few hz start supply hf reach hb A
  refine ⟨P,sym,precise,bound.trans ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left fit
    (by positivity : (0:ℝ) ≤ D*Z))
  unfold allocation
  ring

end Ten.Reload
end

#print axioms Ten.Reload.positiveRatio
#print axioms Ten.Reload.fullRatio
#print axioms Ten.Reload.smallRatio
#print axioms Ten.Reload.auxiliaryPrice
#print axioms Ten.Reload.chooseRatio
#print axioms Ten.Reload.precisionByGrowth
end

section
/-!
# One extra step allows up to 46 percent support
-/

open Equiv Finset Real
open scoped Classical
noncomputable section
namespace Ten.Shrink

variable {X : Type*} [Fintype X] [DecidableEq X] {g u : Perm X} {x : X}
open Ten.Three Ten.Markers
variable {L : Subgroup (Perm X)} {p q : Law L} {a b c d i j : X}
variable {D : Law.Gauge L} {R W C : ℝ} {f : L}
theorem widerPrice {m N : ℝ} (hn : 0 < N) (lo : 1000 ≤ m) (hi : m ≤ 0.46*N) :
    linear m N ≤ 0.977*m := by
  have g := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 2.08*N-2*m by linarith)
  have h := mul_nonneg (show 0 ≤ m by linarith) g
  unfold linear
  field_simp
  linarith only [h,mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg N),sq_nonneg N]

theorem widerStep (h : Four p) (sym : p.rev = p) (inside : p.inside D R)
    (hn : 4000000 ≤ (Fintype.card X:ℝ)) (hr : 0 ≤ R) (hf : D.dist f ≤ R) (ne : f ≠ 1)
    (small : (f.val.support.card:ℝ) ≤ 0.46*Fintype.card X) :
    ∃ y : L, y ≠ 1 ∧ D.dist y ≤ 8*R ∧
      (y.val.support.card:ℝ) < 0.45*Fintype.card X := by
  rcases lt_or_ge (f.val.support.card:ℝ) (0.45*Fintype.card X) with a|a
  · exact ⟨f,ne,by linarith,a⟩
  have pos : 0 < (Fintype.card X:ℝ) := by linarith
  have few : f.val.support.card < Fintype.card X := Nat.cast_lt.mp
    (show (f.val.support.card:ℝ) < _ by linarith)
  have ne' : f.val ≠ 1 := fun e => ne (Subtype.ext e)
  obtain ⟨y,off,dist,price⟩ := shortStep hf inside (selectLinear f.val ne' few h sym)
  refine ⟨y,off,dist,?_⟩
  linarith only [price.trans (widerPrice pos (by linarith) small),pos,small]

end Ten.Shrink
end

/-!
## From a nonidentity permutation of support at most 46 percent to all three-cycles
-/

open Equiv Finset Real Filter
open scoped Classical
noncomputable section
namespace Ten.Shrink
variable {n : ℕ} {L : Subgroup (Perm (Fin n))} {p : Law L}
    {D : Law.Gauge L} {R ε : ℝ} {f : L}
theorem fixedAndSupport (g : L) :
    Involution.fixedCount (Fin n) g + g.val.support.card = n := by
  have a := card_filter_add_card_filter_not (s:=univ) (fun i : Fin n => g.val i = i)
  rw [card_univ,Fintype.card_fin] at a
  have c : Involution.fixedCount (Fin n) g + g.val.support.card = n := by
    have e : g.val.support = univ.filter fun i : Fin n => ¬g.val i = i := by
      ext i
      simp only [mem_filter,mem_univ,true_and,Perm.mem_support]
    have d : Involution.fixedCount (Fin n) g =
        (univ.filter fun i : Fin n => g.val i = i).card := by
      unfold Involution.fixedCount
      congr 1
      ext i
      simp only [mem_filter,mem_univ,true_and]
      rfl
    rw [e,d]
    exact a
  exact c

theorem widerTest (h : Four p) (sym : p.rev = p) (inside : p.inside D R)
    (hn : 4000000 ≤ (n:ℝ)) (hr : 0 ≤ R) (hf : D.dist f ≤ R) (ne : f ≠ 1)
    (small : (f.val.support.card:ℝ) ≤ 0.46*n) : Reload.SmallAt D (8*R) := by
  rw [← Fintype.card_fin n] at hn
  obtain ⟨y,off,dist,cap⟩ := widerStep h sym inside hn hr hf ne (by simpa using small)
  refine ⟨y,off,dist,?_⟩
  rw [Fintype.card_fin] at cap
  have b : 100*(y.val.support.card:ℝ) < 45*n := by linarith
  have c : 100*y.val.support.card < 45*n := by exact_mod_cast b
  have e := fixedAndSupport y
  omega

theorem widerCycles (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {D : Law.Gauge L}
      {p : Law L} {R : ℝ} {f : L}, L ≤ alternatingGroup (Fin n) → Four p → p.rev = p →
      p.inside D R → 0 ≤ R → Triples D R → D.dist f ≤ R → f ≠ 1 →
      (f.val.support.card:ℝ) ≤ 0.46*n →
      ∀ v : L, v.val.IsThreeCycle → D.dist v ≤ (n:ℝ)^ε*(8*R) := by
  filter_upwards [allCycles he,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4000000:ℝ))] with n go big
  intro L D p R f even h sym inside hr tr hf ne small
  have le : R ≤ 8*R := by linarith
  refine go even h sym (later inside le) (by positivity) ?_
    (widerTest h sym inside big hr hf ne small)
  intro a b c d e f ha hb
  obtain ⟨u,hu,rest⟩ := tr a b c d e f ha hb
  exact ⟨u,hu.trans le,rest⟩

end Ten.Shrink
end

#print axioms Ten.Shrink.widerPrice
#print axioms Ten.Shrink.widerStep
#print axioms Ten.Shrink.fixedAndSupport
#print axioms Ten.Shrink.widerTest
#print axioms Ten.Shrink.widerCycles
end

section
/-!
# Accounting for the discarded letters when restricting a pair of permutations
-/

open Equiv Finset Real Filter Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {m n s d D b : ℕ}
    {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : H →* L} {ρ : Acting H E} {ξ : E} {R W Z : ℝ}
def Restricts (φ : H →* L) (e : Fin m ↪ Fin n) : Prop :=
  ∀ (g : H) (x : Fin m), g.val (e x) = e ((φ g).val x)

theorem Restricts.agreements {e : Fin m ↪ Fin n} (h : Restricts φ e) (g u : H) :
    agreeCount (φ g).val (φ u).val ≤ agreeCount g.val u.val := by
  unfold agreeCount
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro x hx
  simp only [mem_coe,mem_filter,mem_univ,true_and] at hx ⊢
  rw [h g x,h u x,hx]

def ShortWide (D : Law.Gauge H) (R : ℝ) : Prop :=
  ∃ g : H, g ≠ 1 ∧ D.dist g ≤ R ∧ (g.val.support.card:ℝ) ≤ 0.46*n

theorem Restricts.separated {e : Fin m ↪ Fin n} (h : Restricts φ e)
    (many : 99*n ≤ 100*m) {D : Law.Gauge H} (no : ¬ShortWide D (2*R))
    (g u : H) (short : D.dist g ≤ R) (other : D.dist u ≤ R) (ne : g ≠ u) :
    100*agreeCount (φ g).val (φ u).val ≤ 55*m := by
  by_contra! bad
  have a := h.agreements g u
  rw [agreement g u] at a
  apply no
  refine ⟨u⁻¹*g,fun k => ne (inv_mul_eq_one.mp k).symm,?_,?_⟩
  · apply (D.triangle _ _).trans
    rw [D.rev,two_mul]
    exact add_le_add other short
  have b := Shrink.fixedAndSupport (u⁻¹*g)
  have l : 100*(u⁻¹*g).val.support.card ≤ 46*n := by omega
  have c : 100*((u⁻¹*g).val.support.card:ℝ) ≤ 46*n := by exact_mod_cast l
  linarith only [c]

end Ten.Reload
end

/-!
## Using word counts in the full group for a trace calculation on an invariant set
-/

open Equiv Finset Real Filter Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {m n s d D b : ℕ}
    {H : Subgroup (Perm (Fin n))} {L : Subgroup (Perm (Fin m))}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : H →* L} {ρ : Acting H E} {ξ : E} {R W Z : ℝ}
def Plentiful (ρ : Acting H E) (ξ : E) (d : ℕ) (Z : ℝ) :=
  ∃ V : Finset H, (∀ g ∈ V, (ρ.gauge ξ).dist g ^ 2 ≤ d*Z) ∧
    (n:ℝ)^(3*d) ≤ V.card

theorem Plentiful.rich {e : Fin m ↪ Fin n} (h : Plentiful ρ ξ d Z)
    (res : Restricts φ e) (many : 99*n ≤ 100*m) (hz : 0 ≤ Z) (hd : d ≤ D)
    (no : ¬ShortWide (ρ.gauge ξ) (2*√(D*Z))) :
    Rich φ ρ ξ d Z := by
  have mn : m ≤ n := by simpa using Fintype.card_le_of_injective _ e.injective
  obtain ⟨V,short,vol⟩ := h
  refine ⟨V,√(d*Z),(sq_sqrt (by positivity)).le,?_,?_,?_⟩
  · exact fun g mem => le_sqrt_of_sq_le (short g mem)
  · have sh (g : H) (a : g ∈ V) : (ρ.gauge ξ).dist g ≤ √(D*Z) :=
      le_sqrt_of_sq_le ((short g a).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hz))
    exact fun g a u b => res.separated many no g u (sh g a) (sh u b)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast mn) _).trans vol

end Ten.Reload
end

/-!
## The deterministic part of the passage to many ordered letters
-/

open Equiv Finset Real Filter Ten.Harmonic Ten.SquaresOfRows
open scoped Classical
noncomputable section
namespace Ten.Reload


universe u
theorem largeSetLaw (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {n : ℕ} {H : Subgroup (Perm (Fin n))}
      {L : Subgroup (Perm (Fin m))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (φ : H →* L) (ρ : Acting H E) (ξ : E) {s D b : ℕ} {Z : ℝ}
      {e : Fin m ↪ Fin n}, Restricts φ e → 99*n ≤ 100*m →
      (1000*log m)^2 ≤ s → 1 ≤ s → s ≤ D → 1000*D ≤ m → 2*D^2 ≤ m →
      0 ≤ Z → Holds φ ρ ξ s (s*Z) →
      (∀ d, s ≤ d → d ≤ D → Plentiful ρ ξ d Z) → 100*b ≤ D →
      ShortWide (ρ.gauge ξ) (2*√(D*Z)) ∨
        ∃ p : Law H, p.rev = p ∧ Precise (p.map φ) A b ∧
          ρ.rmsSq ξ p ≤ D*Z*(n:ℝ)^ε := by
  filter_upwards [precisionByGrowth.{0,u} A he] with m go
  intro n H L E _ _ φ ρ ξ s D b Z e res many base hs sd small few hz start supply hb
  by_cases no : ShortWide (ρ.gauge ξ) (2*√(D*Z))
  · exact .inl no
  right
  obtain ⟨p,sym,precise,cost⟩ :=
    go φ ρ ξ base hs sd small few hz start
      (fun d a b => (supply d a b).rich res many hz b no) hb
  have mn : m ≤ n := by simpa using Fintype.card_le_of_injective _ e.injective
  exact ⟨p,sym,precise,cost.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast mn) he.le) (by positivity))⟩

end Ten.Reload
end

#print axioms Ten.Reload.Restricts.agreements
#print axioms Ten.Reload.Restricts.separated
#print axioms Ten.Reload.Plentiful.rich
#print axioms Ten.Reload.largeSetLaw
end

section
/-!
# Finite kernel estimates for discarded paths

Columns index starts. A uniform bound on the discarded mass is only
needed in this direction. In the other direction one suffices.
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Retained

variable {X Y : Type*} [Fintype X] [Fintype Y] {P K T : Matrix X X ℝ}
    {c δ : ℝ} {f : X → ℝ}
def mass (f : X → ℝ) := ∑ i, (f i)^2
def hs (A : Matrix X Y ℝ) := ∑ j, mass (A.col j)

theorem nn (f : X → ℝ) : 0 ≤ mass f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem plus (f g : X → ℝ) : mass (f+g) ≤ 2*(mass f + mass g) := by
  unfold mass
  rw [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => by
    rw [Pi.add_apply]
    nlinarith only [sq_nonneg (f i-g i)]

theorem convex (w f : X → ℝ) (pos : ∀ i, 0 ≤ w i) (small : ∑ i, w i ≤ 1) :
    (∑ i, w i * f i)^2 ≤ ∑ i, w i * (f i)^2 := by
  let b := ∑ i, w i * f i
  have each (i : X) : 2*b*(w i * f i) ≤ w i*b^2 + w i*(f i)^2 := by
    nlinarith only [mul_nonneg (pos i) (sq_nonneg (b-f i))]
  have h := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [← mul_sum,sum_add_distrib,← sum_mul] at h
  change 2*b*b ≤ _ at h
  change b^2 ≤ _
  nlinarith only [h,mul_le_mul_of_nonneg_right small (sq_nonneg b)]

theorem schur (w : Matrix X Y ℝ) (pos : ∀ i j, 0 ≤ w i j)
    (left : ∀ i, ∑ j, w i j ≤ 1) (right : ∀ j, ∑ i, w i j ≤ c) (f : Y → ℝ) :
    mass (w *ᵥ f) ≤ c*mass f := by
  have h := sum_le_sum (s:=univ) fun i _ => convex (w i) f (pos i) (left i)
  refine h.trans ?_
  rw [sum_comm,mass,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (right j) (sq_nonneg _)

end Ten.Retained
end

/-!
## Estimating a retained kernel after subtraction of the uniform kernel
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Retained

variable {X Y : Type*} [Fintype X] [Fintype Y] {P K T : Matrix X X ℝ}
    {c δ : ℝ} {f : X → ℝ}
def flat (X : Type*) [Fintype X] : Matrix X X ℝ :=
  Matrix.of fun _ _ => 1/(Fintype.card X:ℝ)

theorem flatApply (i j : X) : flat X i j = 1/(Fintype.card X:ℝ) := rfl

theorem centerApply (hf : ∑ i, f i = 0) :
    (K-flat X) *ᵥ f = K *ᵥ f := by
  rw [sub_mulVec]
  suffices flat X *ᵥ f = 0 by rw [this,sub_zero]
  ext i
  change (∑ j, flat X i j * f j) = 0
  simp only [flatApply,← mul_sum,hf,mul_zero]

theorem centeredColumn [Nonempty X] (f : X → ℝ) :
    mass (fun i => f i - 1/(Fintype.card X:ℝ)) =
      mass f + 1/(Fintype.card X:ℝ) - 2/(Fintype.card X:ℝ)*(∑ i, f i) := by
  let N := (Fintype.card X:ℝ)
  have pos : 0 < N := by unfold N; positivity
  have eq (i : X) : (f i - 1/N)^2 = (f i)^2 + (1/N)^2 - (2/N)*f i := by ring
  change ∑ i, (f i - 1/N)^2 = _ + 1/N - (2/N)*(∑ i, f i)
  simp only [mass,eq,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum]
  rw [show (Fintype.card X:ℝ)*(1/N)^2 = 1/N by change N*(1/N)^2 = 1/N; field_simp]

theorem centerSmall [Nonempty X] (low : ∀ j, 1-δ ≤ ∑ i, K i j) (cap : hs K ≤ 1+δ) :
    hs (K-flat X) ≤ 3*δ := by
  let N := (Fintype.card X:ℝ)
  have pos : 0 < N := by unfold N; positivity
  have one (j : X) :
      mass ((K-flat X).col j) ≤ mass (K.col j) + (1/N-2/N*(1-δ)) := by
    refine (centeredColumn (K.col j)).le.trans ?_
    rw [add_sub_assoc]
    exact add_le_add le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (low j) (by positivity)) _)
  refine (sum_le_sum (s:=univ) (fun j _ => one j)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  change hs K + N*(1/N-2/N*(1-δ)) ≤ _
  rw [show N*(1/N-2/N*(1-δ)) = -1+2*δ by field_simp;ring]
  linarith only [cap]

theorem operatorBound (K : Matrix X Y ℝ) (f : Y → ℝ) :
    mass (K *ᵥ f) ≤ hs K * mass f := by
  unfold mass hs
  simp only [mass,Matrix.col_apply]
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (K i) f

end Ten.Retained
end

/-!
## A retained part with controlled collision count forces contraction
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Retained

variable {X Y : Type*} [Fintype X] [Fintype Y] {P K T : Matrix X X ℝ}
    {c δ : ℝ} {f : X → ℝ}
structure Full (P : Matrix X X ℝ) : Prop where
  pos : ∀ i j, 0 ≤ P i j
  row : ∀ i, ∑ j, P i j = 1
  col : ∀ j, ∑ i, P i j = 1

structure Piece (K P : Matrix X X ℝ) (δ : ℝ) : Prop where
  pos : ∀ i j, 0 ≤ K i j
  part : ∀ i j, K i j ≤ P i j
  enough : ∀ j, 1-δ ≤ ∑ i, K i j
  small : hs K ≤ 1+δ

theorem Piece.remainder (a : Full P) (b : Piece K P δ) (f : X → ℝ) :
    mass ((P-K) *ᵥ f) ≤ δ*mass f := by
  apply schur
  · exact fun i j => sub_nonneg.mpr (b.part i j)
  · intro i
    simp only [Matrix.sub_apply,sum_sub_distrib,a.row]
    exact sub_le_self _ (sum_nonneg fun j _ => b.pos i j)
  · intro j
    simp only [Matrix.sub_apply,sum_sub_distrib,a.col]
    linarith only [b.enough j]

theorem Piece.gap [Nonempty X] (a : Full P) (b : Piece K P δ)
    (hf : ∑ i, f i = 0) : mass (P *ᵥ f) ≤ 8*δ*mass f := by
  have m := (operatorBound (K-flat X) f).trans (mul_le_mul_of_nonneg_right
    (centerSmall b.enough b.small) (nn f))
  rw [centerApply hf] at m
  have h := plus (K *ᵥ f) ((P-K) *ᵥ f)
  rw [← add_mulVec,add_comm K,sub_add_cancel] at h
  linarith only [h,m,b.remainder a f]

end Ten.Retained
end

#print axioms Ten.Retained.nn
#print axioms Ten.Retained.plus
#print axioms Ten.Retained.convex
#print axioms Ten.Retained.schur
#print axioms Ten.Retained.flatApply
#print axioms Ten.Retained.centerApply
#print axioms Ten.Retained.centeredColumn
#print axioms Ten.Retained.centerSmall
#print axioms Ten.Retained.operatorBound
#print axioms Ten.Retained.Piece.remainder
#print axioms Ten.Retained.Piece.gap
end

section
/-!
# Evolution of the squared distance from uniformity
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Retained

variable {X Y : Type*} [Fintype X] [Fintype Y] {P K T : Matrix X X ℝ}
    {c δ : ℝ} {f : X → ℝ}
theorem Full.total (h : Full P) (f : X → ℝ) :
    ∑ i, (P *ᵥ f) i = ∑ j, f j := by
  change (∑ i, ∑ j, P i j * f j) = _
  rw [sum_comm]
  simp only [← sum_mul,h.col,one_mul]

theorem Full.average (h : Full P) (c : ℝ) :
    P *ᵥ (fun _ => c) = fun _ => c := by
  ext i
  change (∑ j, P i j * c) = c
  rw [← sum_mul,h.row,one_mul]

def centered (f : X → ℝ) : X → ℝ := fun i => f i - 1/(Fintype.card X:ℝ)

theorem Full.center (h : Full P) (f : X → ℝ) :
    P *ᵥ centered f = centered (P *ᵥ f) := by
  change P *ᵥ (f-(fun _ => 1/(Fintype.card X:ℝ))) = _
  rw [mulVec_sub,h.average]
  rfl

variable [Nonempty X]

theorem centeredZero (h : ∑ i, f i = 1) : ∑ i, centered f i = 0 := by
  simp only [centered,sum_sub_distrib,h,sum_const,card_univ,nsmul_eq_mul,
    mul_one_div,div_self (by positivity : (Fintype.card X:ℝ) ≠ 0),sub_self]

theorem centeredMass (h : ∑ i, f i = 1) :
    mass (centered f) = mass f - 1/(Fintype.card X:ℝ) := by
  unfold centered
  rw [centeredColumn,h]
  ring

theorem Piece.drop (a : Full P) (b : Piece K P δ) (small : δ ≤ 1/16)
    (h : ∑ i, f i = 1) :
    mass (P *ᵥ f) - 1/(Fintype.card X:ℝ) ≤
      1/2 * (mass f - 1/(Fintype.card X:ℝ)) := by
  have e := (b.gap a (centeredZero h)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [small] : 8*δ ≤ 1/2) (nn _))
  rw [a.center,centeredMass h,centeredMass ((a.total f).trans h)] at e
  exact e

end Ten.Retained
end

/-!
## A trace bound after logarithmically many repetitions
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Retained

variable {X Y : Type*} [Fintype X] [Fintype Y] {P K T : Matrix X X ℝ}
    {c δ : ℝ} {f : X → ℝ}
variable [DecidableEq X] [Nonempty X] {k : ℕ}

omit [Nonempty X] in
theorem colStep (P : Matrix X X ℝ) (k : ℕ) (j : X) :
    (P^(k+1)).col j = P *ᵥ ((P^k).col j) := by
  rw [pow_succ']
  ext i
  rw [Matrix.col_apply,Matrix.mul_apply]
  rfl

omit [Nonempty X] in
theorem Full.colPow (a : Full P) (k : ℕ) (j : X) : ∑ i, (P^k).col j i = 1 := by
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih => rw [colStep,a.total]; exact ih

theorem Piece.byColumn (a : Full P) (b : Piece K P δ) (small : δ ≤ 1/16)
    (k : ℕ) (j : X) : mass ((P^k).col j) - 1/(Fintype.card X:ℝ) ≤ (1/2:ℝ)^k := by
  induction k with
  | zero =>
    have one : mass ((P^0).col j) = 1 := by simp [mass,Matrix.one_apply]
    rw [one,pow_zero]
    exact sub_le_self _ (by positivity)
  | succ k ih =>
    rw [colStep,pow_succ']
    exact (b.drop a small (a.colPow k j)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem Piece.two (a : Full P) (b : Piece K P δ) (small : δ ≤ 1/16)
    (fit : Fintype.card X ≤ 2^k) : hs (P^k) ≤ 2 := by
  have z := sum_le_sum (s:=univ) (fun j _ => b.byColumn a small k j)
  rw [sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    mul_one_div,div_self (by positivity : (Fintype.card X:ℝ) ≠ 0)] at z
  have a : (Fintype.card X:ℝ)*(1/2:ℝ)^k ≤ 1 := by
    rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast fit
  unfold hs
  linarith only [z,a]

end Ten.Retained
end

/-!
## The initial trace estimate from a retained subprobability matrix
-/

open Equiv Finset Matrix Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Retained

variable {n s t : ℕ} {L : Subgroup (Perm (Fin n))} {P : Law L}
    {G E : Type*} [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : G →* L} {ρ : Acting G E} {ξ : E} {R W δ : ℝ}
    {K : Matrix (Fin t ↪ Fin n) (Fin t ↪ Fin n) ℝ}
theorem lawFull (P : Law L) (t : ℕ) : Full (P.op t) where
  pos := entryNN P
  row i := by
    have h := column P.rev i
    simpa only [Law.op_rev,conjTranspose_apply,star_trivial] using h
  col := column P

theorem hsTrace (P : Law L) (t : ℕ) :
    Twist.traceAt P.gram.w (fun g : L => g.val) t 1 = hs (P.op t) := by
  rw [traceSum]
  simp only [hs,mass,Matrix.col_apply,sq]

theorem powerFits (n t : ℕ) :
    Fintype.card (Fin t ↪ Fin n) ≤ 2^(digits n*t) := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,pow_mul]
  exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (covers n) t)

theorem Piece.traceLaw (h : Piece K (P.op t) δ) (small : δ ≤ 1/16) (tn : t ≤ n) :
    Twist.traceAt (P.power (digits n*t)).gram.w (fun g : L => g.val) t 1 ≤ 2 := by
  let _ : Nonempty (Fin t ↪ Fin n) := ⟨Fin.castLEEmb tn⟩
  rw [hsTrace,Law.op_power]
  exact h.two (lawFull P t) small (powerFits n t)

theorem Piece.holds {p : Law G} (h : Piece K ((p.map φ).op t) δ)
    (small : δ ≤ 1/16) (tn : t ≤ n) (cost : p.inside (ρ.gauge ξ) R) :
    Holds φ ρ ξ t (4*((digits n*t:ℕ)*R)^2) := by
  refine ⟨p.power (digits n*t),?_,(rmsGram _ _ _).trans
    (mul_le_mul_of_nonneg_left (Centres.rmsInside
      (Law.inside_power _ _ cost _)) (by norm_num))⟩
  rw [Law.mapPower]
  exact h.traceLaw small tn

end Ten.Retained
end

#print axioms Ten.Retained.Full.total
#print axioms Ten.Retained.Full.average
#print axioms Ten.Retained.Full.center
#print axioms Ten.Retained.centeredZero
#print axioms Ten.Retained.centeredMass
#print axioms Ten.Retained.Piece.drop
#print axioms Ten.Retained.colStep
#print axioms Ten.Retained.Full.colPow
#print axioms Ten.Retained.Piece.byColumn
#print axioms Ten.Retained.Piece.two
#print axioms Ten.Retained.lawFull
#print axioms Ten.Retained.hsTrace
#print axioms Ten.Retained.powerFits
#print axioms Ten.Retained.Piece.traceLaw
#print axioms Ten.Retained.Piece.holds
end

section
/-!
# Precomposing with a short walk in order to control the loss in every column
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Retained

variable {X Y : Type*} [Fintype X] [Fintype Y] {P K T : Matrix X X ℝ}
    {c δ : ℝ} {f : X → ℝ}
theorem averageRight (h : Full T) (K : Matrix X X ℝ) :
    hs (K*T) ≤ hs K := by
  have each (i j : X) : ((K*T) i j)^2 ≤ ∑ k, T k j * (K i k)^2 := by
    rw [Matrix.mul_apply]
    simp_rw [mul_comm (K i _) (T _ j)]
    exact convex (fun k => T k j) (K i) (fun k => h.pos k j) (h.col j).le
  unfold hs mass
  simp only [Matrix.col_apply]
  rw [sum_comm]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => each i j).trans_eq ?_
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [← sum_mul,h.row,one_mul]

theorem smooth (a : Full T) (pos : ∀ i j, 0 ≤ K i j)
    (part : ∀ i j, K i j ≤ P i j) (cap : hs K ≤ 1+δ)
    (avg : ∀ j, ∑ k, T k j * (1 - ∑ i, K i k) ≤ δ) :
    Piece (K*T) (P*T) δ := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (pos i k) (a.pos k j)
  · intro i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (part i k) (a.pos k j)
  · intro j
    have v := avg j
    simp only [mul_sub,mul_one,sum_sub_distrib,a.col] at v
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [mul_comm _ (T _ j),← mul_sum]
    linarith only [v]
  exact (averageRight a K).trans cap

end Ten.Retained
end

/-!
## The collision count can be estimated before restriction to a large set
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Retained

variable {X Y : Type*} [Fintype X] [Fintype Y] {P K T : Matrix X X ℝ}
    {c δ : ℝ} {f : X → ℝ}
theorem subSum (e : X ↪ Y) (g : Y → ℝ) (hg : ∀ y, 0 ≤ g y) :
    ∑ x, g (e x) ≤ ∑ y, g y := by
  rw [← sum_image e.injective.injOn]
  exact sum_le_univ_sum_of_nonneg hg

theorem subHS (e : X ↪ Y) (A : Matrix Y Y ℝ) :
    hs (A.submatrix e e) ≤ hs A := by
  have c (j : X) : mass ((A.submatrix e e).col j) ≤ mass (A.col (e j)) :=
    subSum e (fun y => (A y (e j))^2) (fun _ => sq_nonneg _)
  exact (sum_le_sum (s:=univ) fun j _ => c j).trans
    (subSum e (fun j => mass (A.col j)) (fun _ => nn _))

theorem smoothSub (e : X ↪ Y) (A : Matrix Y Y ℝ)
    (a : Full T) (pos : ∀ i j, 0 ≤ A i j)
    (part : ∀ i j, A (e i) (e j) ≤ P i j) (cap : hs A ≤ 1+δ)
    (avg : ∀ j, ∑ k, T k j * (1 - ∑ i, A (e i) (e k)) ≤ δ) :
    Piece ((A.submatrix e e)*T) (P*T) δ :=
  smooth a (fun i j => pos (e i) (e j)) part ((subHS e A).trans cap) avg

end Ten.Retained
end

/-!
## Allowing an exceptional event in a one- or two-coordinate marginal
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Retained

variable {X Y : Type*} [Fintype X] [Fintype Y] {P K T : Matrix X X ℝ}
    {c δ : ℝ} {f : X → ℝ}
variable {B I J : Type*} [Fintype B] [Fintype I] [Fintype J]
    {u : X → Y} {v : X → B} {d M : ℝ}
def fibre (T : Matrix X X ℝ) (u : X → Y) (x : X) (y : Y) :=
  ∑ z, if u z = y then T z x else 0

def Marginal (T : Matrix X X ℝ) (u : X → Y) (c d : ℝ) : Prop :=
  ∃ U : Matrix X X ℝ, (∀ z x, U z x ≤ T z x) ∧
    (∀ x, ∑ z, (T z x - U z x) ≤ d) ∧ (∀ x y, fibre U u x y ≤ c)

theorem onFibres (T : Matrix X X ℝ) (u : X → Y) (x : X) (g : Y → ℝ) :
    ∑ z, T z x * g (u z) = ∑ y, fibre T u x y * g y := by
  simp only [fibre,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=univ) (t:=univ)]
  simp

theorem Marginal.bound (h : Marginal T u c d) (x : X) (g : Y → ℝ)
    (pos : ∀ y, 0 ≤ g y) (cap : ∀ y, g y ≤ 1) :
    ∑ z, T z x * g (u z) ≤ d+c*∑ y, g y := by
  obtain ⟨U,le,err,smooth⟩ := h
  have a (z : X) : T z x * g (u z) ≤ (T z x - U z x) + U z x * g (u z) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le z x)) (sub_nonneg.mpr (cap (u z)))]
  refine (sum_le_sum (s:=univ) (fun z _ => a z)).trans ?_
  rw [sum_add_distrib,onFibres U u x g,mul_sum]
  exact add_le_add (err x)
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (smooth x y) (pos y))

end Ten.Retained
end

/-!
## Bounding all discarded paths by local tests on one and two coordinates
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Retained

variable {X Y : Type*} [Fintype X] [Fintype Y] {P K T : Matrix X X ℝ}
    {c δ : ℝ} {f : X → ℝ}
variable {B I J : Type*} [Fintype B] [Fintype I] [Fintype J]
    {u : X → Y} {v : X → B} {d M : ℝ}
def Probes (T : Matrix X X ℝ) (u : I → X → Y) (g : I → Y → ℝ) (M : ℝ) : Prop :=
  ∀ i, ∃ c d : ℝ, Marginal T (u i) c d ∧ (∀ y, 0 ≤ g i y) ∧
    (∀ y, g i y ≤ 1) ∧ d+c*∑ y, g i y ≤ M

theorem Probes.total {u : I → X → Y} {g : I → Y → ℝ} (a : Probes T u g M)
    (x : X) : ∑ z, T z x * (∑ i, g i (u i z)) ≤ Fintype.card I*M := by
  simp only [mul_sum]
  rw [sum_comm]
  have h (i : I) : ∑ z, T z x * g i (u i z) ≤ M := by
    obtain ⟨c,d,cap,nn,bound,fit⟩ := a i
    exact (cap.bound x (g i) nn bound).trans fit
  refine (sum_le_sum (s:=univ) (fun i _ => h i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem byLocalTests {u : I → X → Y} {g : I → Y → ℝ}
    {v : J → X → B} {h : J → B → ℝ} {M' : ℝ} {l : X → ℝ}
    (a : Full T) (one : Probes T u g M) (two : Probes T v h M')
    (localLoss : ∀ z, l z ≤ (∑ i, g i (u i z)) + ∑ j, h j (v j z))
    (small : Fintype.card I*M + Fintype.card J*M' ≤ δ) (x : X) :
    ∑ z, T z x * l z ≤ δ := by
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (localLoss z) (a.pos z x)).trans ?_
  simp only [mul_add,sum_add_distrib]
  exact (add_le_add (one.total x) (two.total x)).trans small

end Ten.Retained
end

/-!
## Combining the short walk with the retained paths and paying for repetitions
-/

open Equiv Finset Matrix Ten.Reload
open scoped Classical
noncomputable section
namespace Ten.Retained

variable {n s t : ℕ} {L : Subgroup (Perm (Fin n))} {P : Law L}
    {G E : Type*} [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : G →* L} {ρ : Acting G E} {ξ : E} {R W δ : ℝ}
    {K : Matrix (Fin t ↪ Fin n) (Fin t ↪ Fin n) ℝ}
variable {Y B C I J : Type*} [Fintype Y] [Fintype B] [Fintype C]
    [Fintype I] [Fintype J] {M M' U : ℝ}
    {u : I → (Fin t ↪ Fin n) → B} {g : I → B → ℝ}
    {v : J → (Fin t ↪ Fin n) → C} {h : J → C → ℝ}
theorem fromProbes {p w : Law G} (e : (Fin t ↪ Fin n) ↪ Y) (A : Matrix Y Y ℝ)
    (pos : ∀ i j, 0 ≤ A i j)
    (part : ∀ i j, A (e i) (e j) ≤ (p.map φ).op t i j)
    (cap : hs A ≤ 1+δ)
    (one : Probes ((w.map φ).op t) u g M)
    (two : Probes ((w.map φ).op t) v h M')
    (loss : ∀ z, 1 - (∑ i, A (e i) (e z)) ≤
      (∑ i, g i (u i z)) + ∑ j, h j (v j z))
    (fit : Fintype.card I*M + Fintype.card J*M' ≤ δ)
    (small : δ ≤ 1/16) (tn : t ≤ n)
    (walk : p.inside (ρ.gauge ξ) R) (short : w.inside (ρ.gauge ξ) U) :
    Holds φ ρ ξ t (4*((digits n*t:ℕ)*(R+U))^2) := by
  have full := lawFull (w.map φ) t
  have b := smoothSub e A full pos part cap (byLocalTests full one two loss fit)
  rw [← Law.op_prod,← Law.mapProd] at b
  exact b.holds small tn (Law.inside_prod _ _ _ walk short)

end Ten.Retained
end

#print axioms Ten.Retained.averageRight
#print axioms Ten.Retained.smooth
#print axioms Ten.Retained.subSum
#print axioms Ten.Retained.subHS
#print axioms Ten.Retained.smoothSub
#print axioms Ten.Retained.onFibres
#print axioms Ten.Retained.Marginal.bound
#print axioms Ten.Retained.Probes.total
#print axioms Ten.Retained.byLocalTests
#print axioms Ten.Retained.fromProbes
end

section
/-!
# Collision probability for two independent words
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Retained


open Ten.Three
variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    (p : Law I) (q : Law J) (F : I → X → Y) (keep : I → X → Prop)
theorem probPair (A : I → Prop) (B : J → Prop) :
    prob (pair p q) (fun z => A z.1 ∧ B z.2) = prob p A * prob q B := by
  have e (a b : Prop) : chance (a ∧ b) = chance a * chance b := by
    by_cases ha : a <;> by_cases hb : b <;> simp [chance,ha,hb]
  simp only [prob,mean,pair,Fintype.sum_prod_type,e,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def keptKernel : Matrix Y X ℝ :=
  Matrix.of fun y x => prob p (fun i => keep i x ∧ F i x = y)

omit [Fintype X] [Fintype Y] in
theorem keptPos (y : Y) (x : X) : 0 ≤ keptKernel p F keep y x :=
  sum_nonneg fun i _ => mul_nonneg (p.nn i) (chancePos _)

omit [Fintype X] in
theorem keptSum (x : X) : ∑ y, keptKernel p F keep y x = prob p (fun i => keep i x) := by
  unfold keptKernel
  simp only [Matrix.of_apply,prob,mean]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  by_cases h : keep i x <;> simp [chance,h]

def collide (x : X) (z : I × I) :=
  keep z.1 x ∧ keep z.2 x ∧ F z.1 x = F z.2 x

omit [Fintype X] in
theorem collision (x : X) :
    mass ((keptKernel p F keep).col x) = prob (pair p p) (collide F keep x) := by
  have a (y : Y) : (keptKernel p F keep y x)^2 =
      prob (pair p p) (fun z => (keep z.1 x ∧ F z.1 x = y) ∧
        (keep z.2 x ∧ F z.2 x = y)) := by
    rw [sq]
    exact (probPair p p (fun i => keep i x ∧ F i x = y)
      (fun i => keep i x ∧ F i x = y)).symm
  simp only [mass,Matrix.col_apply,a,prob,mean]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum]
  rw [sum_eq_single (F z.1 x)]
  · simp [collide,eq_comm]
  · intro y _ ne
    simp [chance,Ne.symm ne]
  · simp

theorem collisionSum :
    hs (keptKernel p F keep) = ∑ x, prob (pair p p) (collide F keep x) := by
  simp only [hs,collision]

end Ten.Retained
end

/-!
## From an average collision bound to a high probability estimate
-/

open Equiv Finset Matrix
open scoped Classical
noncomputable section
namespace Ten.Retained


open Ten.Three
variable {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
    {p : Law I} {A : I → Matrix X X ℝ} {δ ε τ : ℝ}
def deficit (K : Matrix X X ℝ) := 1 - (∑ j, ∑ i, K i j)/(Fintype.card X:ℝ)

theorem deficitNN {K : Matrix X X ℝ} (col : ∀ j, ∑ i, K i j ≤ 1) :
    0 ≤ deficit K := by
  unfold deficit
  apply sub_nonneg.mpr
  rw [div_le_iff₀ (by positivity),one_mul]
  simpa using sum_le_sum (s:=univ) (fun j _ => col j)

theorem deviation (K : Matrix X X ℝ) : 1 ≤ hs K + 2*deficit K := by
  have one (j : X) : 0 ≤ mass (K.col j) + 1/(Fintype.card X:ℝ) -
      2/(Fintype.card X:ℝ)*(∑ i, K i j) := by
    exact (nn _).trans (centeredColumn (K.col j)).le
  have h := sum_nonneg (s:=univ) fun j _ => one j
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one_div,div_self (by positivity : (Fintype.card X:ℝ) ≠ 0),← mul_sum] at h
  unfold hs deficit
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem rareLarge (pos : 0 < δ)
    (col : ∀ a j, ∑ i, A a i j ≤ 1)
    (upper : mean p (fun a => hs (A a)) ≤ 1+ε)
    (lost : mean p (fun a => deficit (A a)) ≤ τ) :
    prob p (fun a => 1+δ < hs (A a)) ≤ (ε+2*τ)/δ := by
  apply (le_div_iff₀ pos).mpr
  have each (a : I) :
      1 + δ*chance (1+δ < hs (A a)) ≤ hs (A a) + 2*deficit (A a) := by
    by_cases high : 1+δ < hs (A a)
    · simp only [chance,ite_eq_left high,mul_one]
      exact high.le.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (deficitNN (col a))))
    simp only [chance,ite_eq_right high,mul_zero,add_zero]
    exact deviation _
  have b := meanLe p each
  rw [meanAdd,meanAdd,Markers.meanConst,Markers.meanScale,Markers.meanScale] at b
  unfold prob
  linarith only [b,upper,lost]

end Ten.Retained
end

#print axioms Ten.Retained.probPair
#print axioms Ten.Retained.keptPos
#print axioms Ten.Retained.keptSum
#print axioms Ten.Retained.collision
#print axioms Ten.Retained.collisionSum
#print axioms Ten.Retained.deficitNN
#print axioms Ten.Retained.deviation
#print axioms Ten.Retained.rareLarge
end
