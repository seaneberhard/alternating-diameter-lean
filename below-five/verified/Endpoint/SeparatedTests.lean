import Ten.ProductLaw
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Ten.HalfSupport
import Six.TraceTest
import Mathlib.Algebra.BigOperators.Fin

/-!
# One test for all letters of a generating alphabet

Suppose each probability distribution on an alphabet gives a test with
expected cost at most 4. If the set of cost profiles is convex, one test
has cost less than 5 on every letter. An open convex box suffices and no
compactness of the set of tests is needed.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Test

open Finset

variable {G : Type*} [Fintype G]

def box (S : Set G) : Set (G → ℝ) := {f | ∀ i ∈ S, f i < 5}

theorem boxOpen (S : Set G) : IsOpen (box S) := by
  change IsOpen {f : G → ℝ | ∀ i, i ∈ S → f i < 5}
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  by_cases hi : i ∈ S
  · simp only [hi,true_implies]
    exact isOpen_lt (continuous_apply i) continuous_const
  · simp [hi]

omit [Fintype G] in
theorem boxConvex (S : Set G) : Convex ℝ (box S) := by
  intro f hf g hg a b ha hb sum i hi
  change a*f i + b*g i < 5
  have u := hf i hi
  have v := hg i hi
  rcases ha.eq_or_lt with z|p
  · have one : b = 1 := by linarith
    simpa [← z,one] using v
  · linarith only [sum,mul_lt_mul_of_pos_left u p,mul_le_mul_of_nonneg_left v.le hb]

theorem linSum (f : StrongDual ℝ (G → ℝ)) (z : G → ℝ) :
    f z = ∑ i, f (Pi.single i 1) * z i := by
  have e : ∑ i, z i • (Pi.single i (1:ℝ) : G → ℝ) = z := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = f (∑ i, z i • (Pi.single i (1:ℝ) : G → ℝ)) := congrArg f e.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem generatorBox [Group G] (S : Set G) (one : 1 ∈ S)
    (T : Set (G → ℝ)) (cv : Convex ℝ T)
    (test : ∀ p : Law G, (∀ i, p.w i ≠ 0 → i ∈ S) →
      ∃ z ∈ T, ∑ i, p.w i * z i ≤ 4) :
    ∃ z ∈ T, ∀ i ∈ S, z i < 5 := by
  by_contra no
  have disj : Disjoint (box S) T :=
    Set.disjoint_left.mpr (fun _ h h' => no ⟨_,h',h⟩)
  obtain ⟨f,u,lt,ge⟩ := geometric_hahn_banach_open (boxConvex S) (boxOpen S) cv disj
  have hu : 0 < u := by
    simpa using lt 0 (fun _ _ => by simp)
  let w : G → ℝ := fun i => f (Pi.single i 1)
  have all (i : G) (ne : w i ≠ 0) : i ∈ S ∧ 0 < w i := by
    by_contra bad
    have h : (u / w i) • (Pi.single i 1 : G → ℝ) ∈ box S := by
      intro j hj
      by_cases e : j = i
      · subst j
        have hi : w i < 0 := lt_of_le_of_ne (le_of_not_gt fun p => bad ⟨hj,p⟩) ne
        simp only [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
        exact (div_neg_of_pos_of_neg hu hi).trans (by norm_num)
      · simp [e]
    have e := lt _ h
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne] at e
    exact lt_irrefl _ e
  have nn (i : G) : 0 ≤ w i :=
    (eq_or_ne (w i) 0).elim (fun e => e.ge) (fun e => (all i e).2.le)
  obtain ⟨z,hz,_⟩ := test (Law.unitLaw G) (fun i h => by
    by_cases e : i = 1
    · exact e.symm ▸ one
    · simp [Law.unitLaw,e] at h)
  have somePos : ∃ i, 0 < w i := by
    by_contra! neg
    have l := ge z hz
    rw [linSum f z] at l
    have z0 : ∀ i, f (Pi.single i 1) = 0 := fun i => le_antisymm (neg i) (nn i)
    simp only [z0,zero_mul,sum_const_zero] at l
    exact hu.not_ge l
  let A := ∑ i, w i
  have ap : 0 < A := by
    obtain ⟨i,hi⟩ := somePos
    exact hi.trans_le (single_le_sum (fun j _ => nn j) (mem_univ i))
  let p : Law G := ⟨fun i => w i/A,fun i => div_nonneg (nn i) ap.le,
    by rw [← sum_div];exact div_self ap.ne'⟩
  obtain ⟨v,hv,cheap⟩ := test p (fun i h =>
    (all i (by intro e;exact h (show w i/A = 0 by rw [e,zero_div]))).1)
  change ∑ i, w i/A * v i ≤ 4 at cheap
  simp only [div_mul_eq_mul_div,← sum_div,div_le_iff₀ ap] at cheap
  have upper := lt (fun _ => 4) (fun _ _ => by norm_num)
  have lower := ge _ hv
  rw [linSum,← sum_mul] at upper
  rw [linSum] at lower
  change A * 4 < u at upper
  change u ≤ ∑ i, w i * v i at lower
  linarith only [lower,upper,cheap]

end Ten.Test
end

/-!
## A short positive walk for an arbitrary distribution on the alphabet

For each probability law p on the letters, add a holding probability
of one half and take the independent quotient. The result is positive
and pays for at least a quarter of the original energy.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Test

open Six.TraceRegular Matrix Finset
variable {G : Type*} [Group G] [Fintype G] (p q : Law G)

theorem kernelProd : K (p.prod q).w = K p.w * K q.w := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,K_apply]
  change ∑ u, p.w u * q.w (u⁻¹ * (i*j⁻¹)) = _
  symm
  refine Fintype.sum_equiv (Equiv.divLeft i) _ _ fun l => ?_
  simp [K_apply,div_eq_mul_inv,← mul_assoc]

theorem kernelRev : K p.rev.w = (K p.w)ᴴ := by
  apply Matrix.ext
  intro i j
  simp [K_apply,Law.rev,conjTranspose_apply]

theorem kernelGram : (K p.gram.w).PosSemidef := by
  rw [Law.gram,kernelProd,kernelRev]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem kernelPower [DecidableEq G] (k : ℕ) : K (p.power k).w = (K p.w)^k := by
  induction k with
  | zero =>
    rw [Law.power,pow_zero]
    apply Matrix.ext
    intro i j
    simp [K_apply,Law.unitLaw,Matrix.one_apply,mul_inv_eq_one]
  | succ k ih =>
    rw [Law.power,kernelProd,ih,pow_succ']

def hold : Law G where
  w g := ((Law.unitLaw G).w g + p.w g)/2
  nn g := div_nonneg (add_nonneg ((Law.unitLaw G).nn _) (p.nn _)) (by norm_num)
  total := by rw [← sum_div,sum_add_distrib,(Law.unitLaw G).total,p.total];norm_num

theorem holdNear {d : Law.Gauge G} (hp : p.inside d 1) :
    (hold p).gram.inside d 2 := by
  have near : (hold p).inside d 1 := by
    intro g hg
    by_cases e : g = 1
    · rw [e,d.unit];norm_num
    · exact hp _ (by intro h;exact hg (by simp [hold,Law.unitLaw,e,h]))
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact Law.inside_prod _ _ _ (Law.inside_rev _ _ near) near

theorem holdEnergy (f : G → ℝ) (hf : ∀ i, 0 ≤ f i)
    (low : ∑ g, (hold p).gram.w g * f g ≤ 1) :
    ∑ g, p.w g * f g ≤ 4 := by
  rw [Law.gram,Law.mean_prod,Law.mean_rev] at low
  have each (i : G) : 0 ≤ ∑ v, (hold p).w v * f (i⁻¹*v) :=
    sum_nonneg fun g _ => mul_nonneg ((hold p).nn _) (hf _)
  have a := (single_le_sum (f:=fun i => (hold p).w i * ∑ v, (hold p).w v * f (i⁻¹*v))
    (fun g _ => mul_nonneg ((hold p).nn _) (each g)) (mem_univ (1:G))).trans low
  have b : (1:ℝ)/2 ≤ (hold p).w 1 := by
    simp only [hold,Law.unitLaw,ite_true]
    linarith only [p.nn 1]
  have c := (mul_le_mul_of_nonneg_right b (each 1)).trans a
  simp only [inv_one,one_mul] at c
  have d' : ∑ g, p.w g * f g ≤ 2 * ∑ g, (hold p).w g * f g := by
    rw [mul_sum]
    apply sum_le_sum
    intro g _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hf g)
    change p.w g ≤ 2 * (((Law.unitLaw G).w g + p.w g)/2)
    linarith only [(Law.unitLaw G).nn g]
  linarith only [d',c]

end Ten.Test
end

/-!
## Convexity of the profiles that obstruct every cheap return

The squared displacement is a sum over copies of the regular
representation. Taking direct sums realizes convex combinations.
Hence separating a box gives a single vector, even if the returning law
is allowed to depend on the vector.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Test

open Six.TraceRegular Six.TraceCommon Finset
variable {G : Type*} [Group G] [Fintype G] {k l : ℕ}

abbrev V (G : Type*) [Fintype G] (k : ℕ) := Fin k → EuclideanSpace ℝ G

def profile (z : V G k) (u : G) := ∑ i, ‖ρ u (z i) - z i‖ ^ 2

theorem profileNN (z : V G k) (u : G) : 0 ≤ profile z u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem profileAdd (z : V G k) (w : V G l) :
    profile (Fin.append z w) = profile z + profile w := by
  funext u
  simp only [profile,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.add_apply]

theorem profileScale (z : V G k) (a : ℝ) :
    profile (a • z) = a^2 • profile z := by
  funext u
  simp only [profile,Pi.smul_apply,map_smul,← smul_sub,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,smul_eq_mul,mul_sum]

variable [DecidableEq G] {N : ℕ}

structure Returns (q : Law G) (M : ℕ) : Prop where
  pos : (K q.w).PosSemidef
  long : 0 < M
  trace : (Fintype.card G:ℝ) * (K q.w ^ M) 1 1 ≤ 3/2
  size : log (2*(Fintype.card G:ℝ)) ≤ 2*M

def Strong (N : ℕ) (f : G → ℝ) :=
  ∀ (q : Law G) (M : ℕ), Returns q M →
    (N:ℝ) ≤ 6 * (∑ u, q.w u * f u) * M

def profiles (G : Type*) [Group G] [Fintype G] [DecidableEq G] (N : ℕ) : Set (G → ℝ) :=
  {f | (∃ k, ∃ z : V G k, profile z = f) ∧ Strong N f}

theorem strongConvex {f g : G → ℝ} (hf : Strong N f) (hg : Strong N g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b = 1) :
    Strong N (a • f + b • g) := by
  intro q M mix
  have e : (∑ u, q.w u * (a • f + b • g) u) =
      a * ∑ u, q.w u * f u + b * ∑ u, q.w u * g u := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum,
      mul_left_comm]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (hf q M mix) ha,
    mul_le_mul_of_nonneg_left (hg q M mix) hb,
    congrArg (fun x => x*(N:ℝ)) ab]

theorem profileConvex : Convex ℝ (profiles G N) := by
  rintro f ⟨⟨k,z,rfl⟩,hf⟩ g ⟨⟨l,w,rfl⟩,hg⟩ a b ha hb ab
  refine ⟨⟨k+l,Fin.append (√a • z) (√b • w),?_⟩,strongConvex hf hg ha hb ab⟩
  rw [profileAdd,profileScale,profileScale,sq_sqrt ha,sq_sqrt hb]

end Ten.Test
end

#print axioms Ten.Test.generatorBox
#print axioms Ten.Test.kernelGram
#print axioms Ten.Test.kernelPower
#print axioms Ten.Test.holdNear
#print axioms Ten.Test.holdEnergy
#print axioms Ten.Test.profileConvex
