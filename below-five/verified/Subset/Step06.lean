import Subset.Step05

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/GridError.lean -/
/-!
# From a tensor defect to the cost of a coupled grid

In §2 take Z = Fin p → Fin n, X = Fin n, B the words, I = Fin p → Fin ℓ,
L = Fin p → Fin ℓ → Fin n.  Take ν uniform, π the conditional resampling
coupling on the letters in the lists, and w constant with sum n^p.
The output cost has precisely the orientation of the permutation b'⁻¹ b
in the trace identity. No independence of the words within π is used.
-/

noncomputable section

open Finset Equiv
namespace Diameter250.Faster.Independent.GridError

variable {B X Z L I : Type*} [Fintype X] [Fintype I]

/-- Counting-norm defect at one input. The output coordinate here is the
original one, before the permutation acts. -/
def err (T : Z → X → ℝ) (a : B → Z → Z) (ρ : B → Perm X) (b : B) (z : Z) : ℝ :=
  ∑ x, (T z x - T (a b z) (ρ b x)) ^ 2

def cost (T : Z → X → ℝ) (z : I → Z) (w : I → ℝ) (h : Perm X) : ℝ :=
  ∑ i, w i * ∑ x, (T (z i) x - T (z i) (h x)) ^ 2

variable (T : Z → X → ℝ) (a : B → Z → Z) (ρ : B → Perm X)

theorem column_bound (z : Z) (b c : B) (eq : a b z = a c z) :
    (∑ x, (T z x - T z (((ρ c)⁻¹ * ρ b) x)) ^ 2) ≤
      2 * err T a ρ b z + 2 * err T a ρ c z := by
  let h := (ρ c)⁻¹ * ρ b
  have reindex : err T a ρ c z =
      ∑ x, (T z (h x) - T (a b z) (ρ b x)) ^ 2 := by
    unfold err
    rw [← Equiv.sum_comp h (fun y => (T z y - T (a c z) (ρ c y)) ^ 2)]
    have he : ∀ x, ρ c (h x) = ρ b x := fun _ => (ρ c).apply_symm_apply _
    simp only [eq, he]
  rw [reindex, err, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  change (T z x - T z (h x)) ^ 2 ≤ _
  nlinarith only [sq_nonneg (T z x + T z (h x) - 2 * T (a b z) (ρ b x))]

/-- With the grid fixed, only the two marginals of the coupling enter. -/
theorem fixed_grid (μ : Law B) (π : Law (B × B)) (z : I → Z) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : π.IsCoupling μ μ)
    (ha : ∀ p ∈ π.support, ∀ i, a p.1 (z i) = a p.2 (z i)) :
    π.ex (fun p => cost T z w ((ρ p.2)⁻¹ * ρ p.1)) ≤
      4 * μ.ex (fun b => ∑ i, w i * err T a ρ b (z i)) := by
  let e (b : B) := ∑ i, w i * err T a ρ b (z i)
  calc
    _ ≤ π.ex (fun p => 2 * e p.1 + 2 * e p.2) := by
      refine π.ex_mono_support fun p hp => ?_
      unfold cost e
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      exact (mul_le_mul_of_nonneg_left
        (column_bound T a ρ (z i) p.1 p.2 (ha p hp i)) (hw i)).trans_eq (by ring)
    _ = 4 * μ.ex e := by
      have fst : π.ex (fun p => e p.1) = μ.ex e := congrArg (·.ex e) hc.1
      have snd : π.ex (fun p => e p.2) = μ.ex e := congrArg (·.ex e) hc.2
      rw [Law.ex_add, Law.ex_const_mul, Law.ex_const_mul, fst, snd]
      ring

variable [Fintype Z] [Nonempty Z]

/-- The input law at each index is uniform. Dependence across indices and
dependence of the coupling on all the lists are allowed. -/
theorem grid_exchange (μ : Law B) (ν : Law L) (π : L → Law (B × B))
    (z : L → I → Z) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = Fintype.card Z)
    (hz : ∀ i, ν.map (fun l => z l i) = unif Z)
    (hc : ∀ l, (π l).IsCoupling μ μ)
    (ha : ∀ l, ∀ p ∈ (π l).support, ∀ i, a p.1 (z l i) = a p.2 (z l i)) :
    ν.ex (fun l => (π l).ex (fun p => cost T (z l) w ((ρ p.2)⁻¹ * ρ p.1))) ≤
      4 * μ.ex (fun b => ∑ u, err T a ρ b u) := by
  apply (ν.ex_mono (fun l => fixed_grid T a ρ μ (π l) (z l) w hw (hc l) (ha l))).trans_eq
  rw [ν.ex_const_mul, ν.ex_comm μ (fun l b => ∑ i, w i * err T a ρ b (z l i))]
  apply congrArg (fun r : ℝ => 4 * r)
  refine μ.ex_congr fun b => ?_
  have one (i : I) : ν.ex (fun l => err T a ρ b (z l i)) = (unif Z).ex (err T a ρ b) :=
    congrArg (·.ex (err T a ρ b)) (hz i)
  rw [ν.ex_sum univ (fun i l => w i * err T a ρ b (z l i))]
  simp only [Law.ex_const_mul, one, ← sum_mul, hs]
  exact (sum_eq_card_mul_ex_unif (err T a ρ b)).symm

/-- The marginal required by grid_exchange for the actual Cartesian grid. -/
theorem grid_uniform {P J : Type*} [Finite P] [Finite J]
    [Nonempty X] (i : P → J) :
    (unif (P → J → X)).map (fun l p => l p (i p)) = unif (P → X) := by
  rw [unif_pi (fun _ : P => J → X), unif_pi (fun _ : P => X)]
  rw [← Law.pi_map (A := fun _ : P => J → X) (B := fun _ : P => X) (fun _ : P => unif (J → X)) (fun p l => l (i p))]
  simp only [unif_pi (fun _ : J => X), Law.pi_map_apply]


end Diameter250.Faster.Independent.GridError
end

/- Sharper/Covariance.lean -/
/-!
In the agreement argument let Z be the set of all input lists, T i z the value at
output i and input z, and ρ v simultaneous relabelling of the inputs by v.  The
test below pairs the output covariance with an arbitrary permutation σ.  Take
σ = b'⁻¹ b after resampling.  Only pair mixing is needed, even for the diagonal,
since the squared distance between rows vanishes there.  We keep the exact
constant direction contribution.  No rank or matrix norm hypothesis enters.
-/

noncomputable section
open Finset Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Faster.Independent.Covariance
variable {n : ℕ} {B : Finset (A n)} {μ : Babai.Law B} {ε : ℝ}
variable {Z : Type*} [Fintype Z]

def mass (T : Fin n → Z → ℝ) : ℝ := ∑ i, ∑ z, T i z ^ 2

def constantMass (T : Fin n → Z → ℝ) : ℝ := (∑ z, (∑ i, T i z)^2) / n

def gram (T : Fin n → Z → ℝ) (i j : Fin n) : ℝ := ∑ z, T i z * T j z

def test (T : Fin n → Z → ℝ) (σ : Perm (Fin n)) : ℝ := ∑ i, gram T i (σ i)

def edge (T : Fin n → Z → ℝ) (i j : Fin n) : ℝ := ∑ z, (T i z - T j z)^2

def relabel (T : Fin n → Z → ℝ) (π : Perm (Fin n)) (τ : Perm Z) :
    Fin n → Z → ℝ := fun i z => T (π i) (τ z)

def error (T U : Fin n → Z → ℝ) : ℝ := ∑ i, ∑ z, (T i z - U i z)^2

lemma edge_gram (T : Fin n → Z → ℝ) (i j : Fin n) :
    edge T i j = gram T i i + gram T j j - 2 * gram T i j := by
  unfold edge gram
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by ring

lemma edge_total (T : Fin n → Z → ℝ) :
    ∑ i, ∑ j, edge T i j = 2 * n * mass T - 2 * ∑ z, (∑ i, T i z)^2 := by
  have hd : ∑ i, gram T i i = mass T := by simp [gram,mass,pow_two]
  have hs : ∑ i, ∑ j, gram T i j = ∑ z, (∑ i, T i z)^2 := by
    unfold gram
    conv_lhs => enter [2, i]; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [pow_two, sum_mul]
    simp only [mul_sum]
  simp only [edge_gram, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, hd, hs]
  ring

lemma edge_test (T : Fin n → Z → ℝ) (σ : Perm (Fin n)) :
    ∑ i ∈ σ.support, edge T i (σ i) = 2 * (mass T - test T σ) := by
  have hf : ∑ i ∈ σ.support, edge T i (σ i) = ∑ i, edge T i (σ i) := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have e : σ i = i := by simpa using hi
    simp [e, edge]
  have hd : ∑ i, gram T i i = mass T := by simp [gram,mass,pow_two]
  have he := Equiv.sum_comp σ (fun i => gram T i i)
  rw [hf]
  simp only [edge_gram, sum_sub_distrib, sum_add_distrib, ← mul_sum, he, hd, test]
  ring

lemma relabel_mass (T : Fin n → Z → ℝ) (π : Perm (Fin n)) (τ : Perm Z) :
    mass (relabel T π τ) = mass T := by
  calc
    _ = ∑ i, ∑ z, T (π i) z ^ 2 := sum_congr rfl fun i _ =>
      Equiv.sum_comp τ (fun z => T (π i) z ^ 2)
    _ = _ := Equiv.sum_comp π (fun i => ∑ z, T i z ^ 2)

lemma relabel_edge (T : Fin n → Z → ℝ) (π : Perm (Fin n)) (τ : Perm Z) (i j : Fin n) :
    edge (relabel T π τ) i j = edge T (π i) (π j) :=
  Equiv.sum_comp τ (fun z => (T (π i) z - T (π j) z)^2)

/-- A relative bound for every nonnegative test vanishing on the diagonal. -/
lemma edge_law (hm : μ.Mixes (Tuples n 2) ε)
    (D : Fin n → Fin n → ℝ) (hn : ∀ i j, 0 ≤ D i j) (hd : ∀ i, D i i = 0)
    {x y : Fin n} (hxy : x ≠ y) :
    |μ.mean (fun v => D (v.val x) (v.val y)) -
      (∑ i, ∑ j, D i j) * (n.descFactorial 2 : ℝ)⁻¹| ≤
      ε * ((∑ i, ∑ j, D i j) * (n.descFactorial 2 : ℝ)⁻¹) := by
  have he : (fun v : A n => D (v.val x) (v.val y)) =
      ∑ i, ∑ j, D i j • event₂ x y i j := by
    ext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_eq_single (v.val x)]
    · rw [sum_eq_single (v.val y)]
      · simp [event₂]
      · intro j _ hj
        simp [event₂, Ne.symm hj]
      · simp
    · intro i _ hi
      simp [event₂, Ne.symm hi]
    · simp
  rw [he, mul_left_comm ε, ← mul_assoc]
  simp only [map_sum, map_smul, smul_eq_mul, sum_mul, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [hd]
  have hp := Babai.Law.mixes_iff.mp hm (pair x y hxy) (pair i j h)
  have hv : (fun v : A n => if v • pair x y hxy = pair i j h then (1:ℝ) else 0) =
      event₂ x y i j := by
    ext v
    simp only [pair_eq,event₂]
  erw [hv, tuple_card] at hp
  rw [← mul_sub, abs_mul, abs_of_nonneg (hn i j), mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (hn i j)

lemma pair_distance (hm : μ.Mixes (Tuples n 2) ε) (hn : 2 ≤ n)
    (T : Fin n → Z → ℝ) {i j : Fin n} (hij : i ≠ j) :
    |μ.mean (fun v => edge T (v.val i) (v.val j)) -
      2 * ((mass T - constantMass T) / (n - 1 : ℝ))| ≤
      ε * (2 * ((mass T - constantMass T) / (n - 1 : ℝ))) := by
  have he : (∑ i, ∑ j, edge T i j) * (n.descFactorial 2 : ℝ)⁻¹ =
      2 * ((mass T - constantMass T) / (n - 1 : ℝ)) := by
    have hp : (1:ℝ) < n := by exact_mod_cast hn
    have hp' : (0:ℝ) < n := by linarith
    have hd : 0 < (n:ℝ) - 1 := by linarith
    rw [edge_total, Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
      Nat.cast_sub (by omega), Nat.cast_one, constantMass]
    field_simp
  rw [← he]
  exact edge_law hm (edge T) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (fun i => by simp [edge]) hij


lemma mean_sum {ι : Type*} (ν : Babai.Law B) (s : Finset ι)
    (f : A n → ι → ℝ) :
    ν.mean (fun v => ∑ i ∈ s, f v i) = ∑ i ∈ s, ν.mean (fun v => f v i) := by
  simp only [ν.weighted, mul_sum]
  rw [sum_comm]

/-- The conjugated covariance has the exact scalar predicted on the orthogonal
complement of the constants, up to relative error ε in the displacement test. -/
theorem twirled_covariance (hm : μ.Mixes (Tuples n 2) ε) (hn : 2 ≤ n)
    (T : Fin n → Z → ℝ) (ρ : A n → Perm Z) (σ : Perm (Fin n)) :
    |mass T - μ.mean (fun v => test (relabel T v.val (ρ v)) σ) -
       σ.support.card * ((mass T - constantMass T) / (n - 1 : ℝ))| ≤
      ε * (σ.support.card * ((mass T - constantMass T) / (n - 1 : ℝ))) := by
  let r := (mass T - constantMass T) / (n - 1 : ℝ)
  let d (v : A n) (i : Fin n) := edge T (v.val i) (v.val (σ i))
  let c (v : A n) := test (relabel T v.val (ρ v)) σ
  have hw : (fun v => ∑ i ∈ σ.support, d v i) =
      (2 : ℝ) • ((fun _ : A n => mass T) - c) := by
    ext v
    have ht := edge_test (relabel T v.val (ρ v)) σ
    simp only [relabel_edge,relabel_mass] at ht
    exact ht
  have hL : |μ.mean (fun v => ∑ i ∈ σ.support, d v i) -
      ∑ _i ∈ σ.support, 2 * r| ≤ ∑ _i ∈ σ.support, ε * (2 * r) := by
    rw [mean_sum, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i hi => ?_
    exact pair_distance hm hn T (mem_support.mp hi).symm
  rw [hw, map_smul, smul_eq_mul, map_sub, μ.const,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hL
  change |mass T - μ.mean c - σ.support.card * r| ≤ ε * (σ.support.card * r)
  rw [abs_le] at hL ⊢
  constructor <;> linarith only [hL.1,hL.2]

private lemma coordinate (a b c d t : ℝ) :
    |2*t*(a*b-c*d)| ≤ t^2*(a^2+d^2) + ((a-c)^2+(b-d)^2) := by
  rw [abs_le]
  constructor
  · nlinarith only [sq_nonneg (t*a+(b-d)),sq_nonneg (t*d+(a-c))]
  · nlinarith only [sq_nonneg (t*a-(b-d)),sq_nonneg (t*d-(a-c))]

lemma test_stability (T U : Fin n → Z → ℝ) (σ : Perm (Fin n)) {t : ℝ} (ht : 0 < t) :
    |test T σ - test U σ| ≤ t * (mass T + mass U) / 2 + error T U / t := by
  have h : |2*t*(test T σ - test U σ)| ≤
      ∑ i, ∑ z, (t^2*((T i z)^2 + (U (σ i) z)^2) +
        ((T i z - U i z)^2 + (T (σ i) z - U (σ i) z)^2)) := by
    unfold test gram
    simp only [← sum_sub_distrib, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun z _ => coordinate _ _ _ _ _
  have hs := Equiv.sum_comp σ (fun i => ∑ z, U i z ^ 2)
  have he := Equiv.sum_comp σ (fun i => ∑ z, (T i z - U i z)^2)
  simp only [sum_add_distrib, ← mul_sum, hs, he] at h
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*t)] at h
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*t)).mp
  apply h.trans
  unfold mass error
  exact le_of_eq (by field_simp; ring)


/-- Uniform in σ, so it is valid to insert a permutation depending on random
lists and their resampled words.  The parameter t can tend to zero slowly. -/
theorem tested_covariance (hm : μ.Mixes (Tuples n 2) ε) (hn : 2 ≤ n)
    (T : Fin n → Z → ℝ) (ρ : A n → Perm Z) (σ : Perm (Fin n)) {t : ℝ} (ht : 0 < t) :
    |mass T - test T σ - σ.support.card * ((mass T - constantMass T) / (n - 1 : ℝ))| ≤
      ε * (σ.support.card * ((mass T - constantMass T) / (n - 1 : ℝ))) +
      (t * mass T + μ.mean (fun v => error T (relabel T v.val (ρ v))) / t) := by
  let c (v : A n) := test (relabel T v.val (ρ v)) σ
  let e (v : A n) := error T (relabel T v.val (ρ v))
  have hc (v : A n) : |c v - test T σ| ≤ t * mass T + t⁻¹ * e v := by
    have h := test_stability T (relabel T v.val (ρ v)) σ ht
    rw [relabel_mass, abs_sub_comm] at h
    apply h.trans
    unfold e
    exact le_of_eq (by ring)
  let k (_ : A n) := test T σ
  let b := (fun _ : A n => t * mass T) + t⁻¹ • e
  have hs : |μ.mean c - test T σ| ≤ t * mass T + μ.mean e / t := by
    have h1 : μ.mean (-b) ≤ μ.mean (c - k) := μ.mono fun v _ => (abs_le.mp (hc v)).1
    have h2 : μ.mean (c - k) ≤ μ.mean b := μ.mono fun v _ => (abs_le.mp (hc v)).2
    simp only [b,k,map_neg,map_add,map_sub,map_smul,smul_eq_mul,μ.const] at h1 h2
    rw [abs_le, div_eq_inv_mul]
    exact ⟨h1,h2⟩
  have ha := twirled_covariance hm hn T ρ σ
  rw [abs_le] at ha hs ⊢
  unfold c e at hs
  constructor <;> linarith only [ha.1,ha.2,hs.1,hs.2]

/-- Scalar target M I / n. For bounded mass, vanishing constant mass, vanishing
ε and mean squared defect o(t) with t → 0, this gives o(1) uniformly in σ. -/
theorem scalar_covariance (hm : μ.Mixes (Tuples n 2) ε) (hn : 2 ≤ n)
    (T : Fin n → Z → ℝ) (ρ : A n → Perm Z) (σ : Perm (Fin n)) {t : ℝ} (ht : 0 < t) :
    |mass T - test T σ - σ.support.card * (mass T / n)| ≤
      ε * (σ.support.card * ((mass T - constantMass T) / (n - 1 : ℝ))) +
      (t * mass T + μ.mean (fun v => error T (relabel T v.val (ρ v))) / t) +
      σ.support.card * ((mass T / n + constantMass T) / (n - 1 : ℝ)) := by
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  have hp' : (0:ℝ) < n := by linarith
  have hd : 0 < (n:ℝ) - 1 := by linarith
  have h0 : 0 ≤ mass T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 0 ≤ constantMass T := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hp'.le
  refine (abs_sub_le (mass T - test T σ)
    (σ.support.card * ((mass T - constantMass T) / (n - 1 : ℝ)))
    (σ.support.card * (mass T / n))).trans
      (add_le_add (tested_covariance hm hn T ρ σ ht) ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [show (mass T - constantMass T) / (n - 1 : ℝ) - mass T / n =
    (mass T / n - constantMass T) / (n - 1 : ℝ) by field_simp; ring,
    abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  have hn0 : 0 ≤ mass T / n := div_nonneg h0 hp'.le
  rw [abs_le]
  constructor <;> linarith only [h1,hn0]

end Diameter250.Faster.Independent.Covariance
end

/- Sharper/OpenCore.lean -/
/-! Normalisation for the repeated-grid proof of the fixed-degree gap. -/
noncomputable section
open Finset Real Babai.Alt Vtlean.NonVN Equiv
namespace Diameter250.Faster.Independent.Core
variable {n : ℕ} {P : Type} [Fintype P] [NeZero n]

abbrev Input (P : Type) (n : ℕ) := P → Fin n
abbrev Arr (P : Type) (n : ℕ) := Input P n → Fin n → ℝ
def move (g : A n) (z : Input P n) : Input P n := fun i => g.val (z i)
def mass (X : Arr P n) : ℝ := (unif (Input P n)).ex fun z => ∑ i, X z i ^ 2
def centre (X : Arr P n) : ℝ := (unif (Input P n)).ex fun z => (∑ i, X z i)^2 / (n:ℝ)
def dist (X Y : Arr P n) : ℝ := (unif (Input P n)).ex fun z => ∑ i, (X z i - Y z i)^2
def shift (X : Arr P n) (g : A n) : Arr P n := fun z i => X (move g z) (g.val i)
def err (X : Arr P n) (g : A n) : ℝ := dist X (shift X g)
def edge (X : Arr P n) (i j : Fin n) : ℝ :=
  (unif (Input P n)).ex fun z => (X z i - X z j)^2
def score (X : Arr P n) (h : Perm (Fin n)) : ℝ := ∑ i, edge X i (h i)
def lines [DecidableEq P] (X : Arr P n) (A : ℝ) : Prop :=
  (∀ z, ∑ i, X z i ^ 2 ≤ A) ∧
  (∀ (z : Input P n) (c : P) (i : Fin n), ∑ a, X (Function.update z c a) i ^ 2 ≤ A)

variable {l K : ℕ}
abbrev Grid (P : Type) (n l : ℕ) := P → Fin l → Fin n
abbrev Index (P : Type) (l : ℕ) := P → Fin l
def pick (z : Grid P n l) (i : Index P l) : Input P n := fun c => z c (i c)
def avg [NeZero l] (Y : Input P n → ℝ) (z : Grid P n l) : ℝ :=
  (unif (Index P l)).ex fun i => Y (pick z i)
def many [NeZero l] [NeZero K] (Y : Input P n → ℝ) (z : Fin K → Grid P n l) : ℝ :=
  (unif (Fin K)).ex fun k => avg Y (z k)
def dif (X : Arr P n) (a b : Fin n) (z : Input P n) : ℝ := (X z a - X z b)^2
def sampled [NeZero l] [NeZero K] (X : Arr P n) (z : Fin K → Grid P n l)
    (h : Perm (Fin n)) : ℝ := ∑ i, many (dif X i (h i)) z
def good [NeZero l] [NeZero K] (X : Arr P n) (η : ℝ) (z : Fin K → Grid P n l) : Prop :=
  ∀ i j, edge X i j ≤ 2 * many (dif X i j) z + η/(n:ℝ)
def words (S : Finset (A n)) (R : ℝ) := unifOn (ball S R) ⟨1,one_ball _ _⟩

def ker (X : Arr P n) (τ : ℝ) : Arr P n := fun z i => max 0 (X z i ^ 2 - τ)
def weight (H : Arr P n) : ℝ := (unif (Input P n)).ex fun z => ∑ i, H z i
def variation (H : Arr P n) (g : A n) : ℝ :=
  (unif (Input P n)).ex fun z => ∑ i, |H z i - shift H g z i|
def cap (X : Arr P n) (τ : ℝ) : Arr P n :=
  fun z i => max (-√τ) (min (√τ) (X z i))
abbrev Rest (c : P) := {i : P // i ≠ c}
abbrev Branch (c : P) := P ⊕ Rest c
variable [DecidableEq P]
def fill (c : P) (a : Fin n) (y : Input (Rest c) n) : Input P n :=
  fun i => if e : i = c then a else y ⟨i,e⟩
def joint (c : P) (H : Arr P n) : Arr (Branch c) n :=
  fun z i => ∑ a, H (z ∘ Sum.inl) a * H (fill c a (z ∘ Sum.inr)) i
def more (c : P) (X : Arr P n) (τ : ℝ) : Arr (Branch c) n :=
  fun z i => √(joint c (ker X τ) z i)
def left (H : Arr P n) (a : Fin n) : ℝ :=
  n * (unif (Input P n)).ex (fun z => H z a)
def right (c : P) (H : Arr P n) (a : Fin n) : ℝ :=
  (unif (Input (Rest c) n)).ex fun y => ∑ i, H (fill c a y) i

end Diameter250.Faster.Independent.Core
end

/- Sharper/FixedMass.lean -/
/-!
In §3 let α index entries of the tensor, ρ be simultaneous relabelling, and
L select two coordinates. For the first deletion L selects the chosen input
and output of f. For the second it selects both inputs of T. In the latter case
the mass on the diagonal is bounded by the spectral truncation estimate.
The tensor has squared norm ≤ 1 in both applications. At threshold 2/n² the
surviving columns give n² times rank-one matrices of trace ≤ 2, and the mean
trace lost is precisely the squared deletion loss. No inverse-law invariance
is required. The more general loss_of_exposure needs one weighted test only.
-/

noncomputable section
open Equiv Finset Babai Babai.Alt

namespace Diameter250.Faster.Independent.FixedMass

variable {α β G : Type*} [Fintype α] [Fintype β] [DecidableEq β]
variable {B : Finset G}

def marginal (L : α → β) (f : α → ℝ) (y : β) : ℝ :=
  ∑ z, if L z = y then f z ^ 2 else 0

def heavy (L : α → β) (f : α → ℝ) (τ : ℝ) : Finset β :=
  univ.filter fun y => τ < marginal L f y

def cut (L : α → β) (f : α → ℝ) (τ : ℝ) (z : α) : ℝ :=
  if L z ∈ heavy L f τ then 0 else f z

def loss (L : α → β) (f : α → ℝ) (τ : ℝ) : ℝ :=
  ∑ z, (cut L f τ z - f z) ^ 2

def energy (μ : Babai.Law B) (ρ : G → Perm α) (f : α → ℝ) : ℝ :=
  μ.mean fun g => ∑ z, (f (ρ g z) - f z) ^ 2

def exposure (μ : Babai.Law B) (ρ : G → Perm α) (L : α → β) (f : α → ℝ) (τ : ℝ) : ℝ :=
  ∑ z, f z ^ 2 * μ.prob (fun g => L (ρ g z) ∈ heavy L f τ)

lemma cut_bound (L : α → β) (f : α → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (y : β) :
    marginal L (cut L f τ) y ≤ τ := by
  by_cases hy : y ∈ heavy L f τ
  · have hh : marginal L (cut L f τ) y = 0 := by
      apply sum_eq_zero
      intro z _
      by_cases hz : L z = y <;> simp [cut, hz, hy]
    exact hh.le.trans hτ
  have hh : marginal L (cut L f τ) y = marginal L f y := by
    apply sum_congr rfl
    intro z _
    by_cases hz : L z = y <;> simp [cut, hz, hy]
  rw [hh]
  exact le_of_not_gt fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩)

lemma loss_eq (L : α → β) (f : α → ℝ) (τ : ℝ) :
    loss L f τ = ∑ z, f z ^ 2 * bit (L z ∈ heavy L f τ) := by
  apply sum_congr rfl
  intro z _
  by_cases hz : L z ∈ heavy L f τ <;> simp [cut, hz]

lemma count_heavy (L : α → β) (f : α → ℝ) (τ : ℝ) :
    (heavy L f τ).card * τ ≤ loss L f τ := by
  let H := heavy L f τ
  calc
    _ = ∑ _y ∈ H, τ := by simp [H]
    _ ≤ ∑ y ∈ H, marginal L f y :=
      sum_le_sum fun y hy => (mem_filter.mp hy).2.le
    _ = loss L f τ := by
      unfold marginal
      rw [sum_comm, loss_eq]
      apply sum_congr rfl
      intro z _
      by_cases hz : L z ∈ heavy L f τ <;> simp [H, hz]

/-- A single escape inequality for the set of overfull columns suffices.
An additive error r costs 6r. The loss is linear in the squared defect. -/
theorem loss_of_exposure (μ : Babai.Law B) (ρ : G → Perm α) (L : α → β) (f : α → ℝ)
    {τ r : ℝ} (h : exposure μ ρ L f τ ≤ (2/3) * loss L f τ + r) :
    loss L f τ ≤ 6 * r + 30 * energy μ ρ f := by
  let H := heavy L f τ
  let F (g : G) := ∑ z, f z ^ 2 * bit (L (ρ g z) ∈ H)
  let E (g : G) := ∑ z, (f (ρ g z) - f z) ^ 2
  have hF : μ.mean F = exposure μ ρ L f τ := by
    unfold F
    rw [μ.linear_sum univ (fun z g => f z ^ 2 * bit (L (ρ g z) ∈ H))]
    exact sum_congr rfl fun z _ => μ.scale _ _
  have hE : μ.mean E = energy μ ρ f := rfl
  have hh : 5 * loss L f τ ≤ μ.mean (fun g => 6 * F g + 30 * E g) := by
    apply μ.lower
    intro g _
    rw [loss_eq, ← Equiv.sum_comp (ρ g) (fun z => f z ^ 2 * bit (L z ∈ heavy L f τ))]
    unfold F E
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    by_cases hz : L (ρ g z) ∈ heavy L f τ
    · simp only [H, bit_yes hz, mul_one]
      nlinarith only [sq_nonneg (5 * f (ρ g z) - 6 * f z)]
    · simp only [H, bit_no hz, mul_zero, zero_add]
      positivity
  rw [μ.mean_add, μ.scale, μ.scale, hF, hE] at hh
  linarith only [hh, h]

/-- Clipping also preserves almost invariance under any second law. -/
theorem energy_cut (μ : Babai.Law B) (ρ : G → Perm α) (L : α → β) (f : α → ℝ) (τ : ℝ) :
    energy μ ρ (cut L f τ) ≤ 3 * energy μ ρ f + 6 * loss L f τ := by
  unfold energy
  rw [← μ.scale, ← μ.const (6 * loss L f τ), ← μ.mean_add]
  apply μ.mono
  intro g _
  let d (z : α) := cut L f τ z - f z
  have hh : 6 * loss L f τ = 3 * (∑ z, d (ρ g z) ^ 2) + 3 * (∑ z, d z ^ 2) := by
    rw [Equiv.sum_comp (ρ g) (fun z => d z ^ 2)]
    change 6 * (∑ z, d z ^ 2) = _
    ring
  rw [hh, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have hs (a b c : ℝ) : (a + b - c)^2 ≤ 3 * a^2 + (3 * b^2 + 3 * c^2) := by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
  apply le_trans _ (hs (f (ρ g z) - f z) (d (ρ g z)) (d z))
  apply le_of_eq
  unfold d
  ring

variable {n : ℕ} {S : Finset (A n)}


def diagonal (L : α → (Fin n × Fin n)) (f : α → ℝ) : ℝ :=
  ∑ z, f z ^ 2 * bit ((L z).1 = (L z).2)

/-- It suffices to bound off-diagonal transition probabilities from above.
There is no restriction on what the law does to a diagonal source. -/
theorem pair_loss (μ : Babai.Law B) (ρ : G → Perm α) (L : α → (Fin n × Fin n)) (f : α → ℝ)
    {τ c : ℝ} (hc : 0 ≤ c) (hcost : c * (∑ z, f z ^ 2) ≤ (2/3) * τ)
    (hu : ∀ z, (L z).1 ≠ (L z).2 → ∀ y, μ.prob (fun g => L (ρ g z) = y) ≤ c) :
    loss L f τ ≤ 6 * diagonal L f + 30 * energy μ ρ f := by
  apply loss_of_exposure
  let H := heavy L f τ
  have hi (z : α) : μ.prob (fun g => L (ρ g z) ∈ H) ≤
      H.card * c + bit ((L z).1 = (L z).2) := by
    by_cases hz : (L z).1 = (L z).2
    · rw [bit_yes hz]
      exact (μ.prob_le_one _).trans (le_add_of_nonneg_left (by positivity))
    rw [bit_no hz, add_zero]
    exact μ.union_bound H (fun y g => L (ρ g z) = y)
      (fun g _ hg => ⟨_,hg,rfl⟩) (fun y _ => hu z hz y)
  calc
    exposure μ ρ L f τ ≤ ∑ z, f z ^ 2 * (H.card * c + bit ((L z).1 = (L z).2)) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hi z) (sq_nonneg _)
    _ = (H.card:ℝ) * (c * ∑ z, f z ^ 2) + diagonal L f := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, diagonal]
      ring
    _ ≤ (2/3) * loss L f τ + diagonal L f := by
      have hv := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg H.card)
      have hw : (H.card:ℝ) * τ ≤ loss L f τ := count_heavy L f τ
      linarith only [hv, hw]

private lemma pair_cap (μ : Babai.Law S) (hm : μ.Mixes (Tuples n 2) (1/100)) (hn : 100 ≤ n)
    {x y : Fin n} (hxy : x ≠ y) (q : (Fin n × Fin n)) :
    μ.prob (fun g => (g.val x, g.val y) = q) ≤ (4/3) / (n:ℝ)^2 := by
  obtain ⟨a,b⟩ := q
  by_cases he : a = b
  · apply μ.cap
    intro g _
    have hne : (g.val x, g.val y) ≠ (a,b) := by
      intro h
      obtain ⟨hl, hr⟩ := Prod.mk.inj h
      exact hxy (g.val.injective (hl.trans (he.trans hr.symm)))
    rw [bit_no hne]
    positivity
  have hu := (abs_le.mp (Babai.Law.mixes_iff.mp hm (pair x y hxy) (pair a b he))).2
  have hpair : (fun g : A n => if g • pair x y hxy = pair a b he then (1:ℝ) else 0) =
      (fun g : A n => bit ((g.val x, g.val y) = (a,b))) := by
    ext g
    simp [bit, pair_eq]
  erw [hpair, tuple_card] at hu
  have hnr : (100:ℝ) ≤ n := by exact_mod_cast hn
  apply le_trans (b := (1 + 1/100) * (n.descFactorial 2 : ℝ)⁻¹)
  · unfold Babai.Law.prob
    linarith only [hu]
  rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hp : 0 < (n:ℝ) := by linarith
  have hq : 0 < (n:ℝ)-1 := by linarith
  field_simp
  nlinarith only [hnr, mul_le_mul_of_nonneg_right hnr hp.le]

/-- The §3 deletion, with the actual pair law from Reduction.Queries. -/
theorem clip_two (μ : Babai.Law S) (ρ : A n → Perm α) (L : α → (Fin n × Fin n)) (f : α → ℝ)
    (hn : 100 ≤ n) (hm : μ.Mixes (Tuples n 2) (precision n 2))
    (hL : ∀ g ∈ S, ∀ z, L (ρ g z) = (g.val (L z).1, g.val (L z).2))
    (hf : (∑ z, f z ^ 2) ≤ 1) :
    (∀ y, marginal L (cut L f (2/(n:ℝ)^2)) y ≤ 2/(n:ℝ)^2) ∧
    loss L f (2/(n:ℝ)^2) ≤ 6 * diagonal L f + 30 * energy μ ρ f := by
  refine ⟨cut_bound L f (by positivity), ?_⟩
  apply pair_loss μ ρ L f (c := (4/3) / (n:ℝ)^2) (by positivity)
  · apply (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (4/3:ℝ) / (n:ℝ)^2)).trans
    exact le_of_eq (by ring)
  intro z hz y
  have he := μ.prob_congr (P := fun g => L (ρ g z) = y)
    (Q := fun g => (g.val (L z).1, g.val (L z).2) = y)
    (fun g hg => by rw [hL g hg z])
  rw [he]
  exact pair_cap μ (hm.weaken (precision_small hn (by decide))) hn hz y

end Diameter250.Faster.Independent.FixedMass
end

/- Sharper/Coordinates.lean -/
/-! Coordinate conventions for the fixed-degree induction. -/
noncomputable section
open Finset Real Babai.Alt Vtlean.NonVN Equiv
namespace Diameter250.Faster.Independent.Coord
open Core
variable {n p : ℕ}

def flat (z : Tuples n (p+1)) : Input (Fin p) n × Fin n :=
  (fun i => (SplitEigen.coords z).1 i, (SplitEigen.coords z).2)
def face (c : Option (Fin p)) (z : Tuples n (p+1)) : Tuples n p :=
  match c with
  | none => (SplitEigen.coords z).1
  | some i => ((Fin.castAddEmb 1).trans
      (Equiv.swap (Fin.castAdd 1 i) (Fin.natAdd p (0 : Fin 1))).toEmbedding).trans z

def raw (f : Tuples n (p+1) → ℝ) (z : Input (Fin p) n) (i : Fin n) : ℝ :=
  ∑ t, if flat t = (z,i) then f t else 0
def tensor (f : Tuples n (p+1) → ℝ) : Arr (Fin p) n :=
  fun z i => √((n:ℝ)^p) * raw f z i
def liftAct (g : A n) : Perm (Tuples n (p+1)) := MulAction.toPerm g
def clip (f : Tuples n (p+1) → ℝ) (τ : ℝ) (t : Tuples n (p+1)) : ℝ := by
  classical
  exact if ∃ c, face c t ∈ FixedMass.heavy (face c) f τ then 0 else f t

def dev (f : Tuples n (p+1) → ℝ) (g : A n) : ℝ :=
  ∑ t, (f (g • t) - f t)^2
end Diameter250.Faster.Independent.Coord
end

/- Sharper/LazyDefect.lean -/
/-!
For the fixed-degree argument, apply `BuildWalk.build` to `mix S R μ` with
`support hR hr`. Its last two identities give the hypotheses of `defect`.
Thus a small Dirichlet form controls both relabelling errors of the same
test function. The factor eight includes the choice of word and the wait.
-/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.LazyDefect
open Core BuildWalk

section General
variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

/-- Compute the mean square displacement for one law before adding the wait. -/
theorem displacement (m : Law G) (f : X → ℝ) :
    (m.ex fun h => ∑ x, (f (h • x) - f x)^2) =
      2 * (Babai.energy f - m.ex (corr f f)) := by
  have e (h : G) : ∑ x, (f (h • x) - f x)^2 =
      2 * (Babai.energy f - corr f f h) := by
    have norm : ∑ x, f (h • x)^2 = Babai.energy f :=
      Equiv.sum_comp (MulAction.toPerm h) (fun x => f x ^ 2)
    calc
      _ = ∑ x, (f (h • x)^2 + f x ^ 2 - 2 * (f x * f (h • x))) :=
        sum_congr rfl fun _ _ => by ring
      _ = 2 * (Babai.energy f - corr f f h) := by
        rw [sum_sub_distrib, sum_add_distrib, norm, ← mul_sum]
        unfold Babai.energy corr
        ring
  rw [m.ex_congr e, m.ex_const_mul, m.ex_sub, m.ex_const]

/-- Inversion preserves autocorrelation, so symmetrisation costs no factor. -/
theorem lazy_form {T : Finset G} {m : Law G} {w v : Babai.Law T}
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f = (m.ex f + m.ex (fun h => f h⁻¹))/2)
    (f : X → ℝ) :
    (m.ex fun h => ∑ x, (f (h • x) - f x)^2) =
      4 * (Babai.energy f - Babai.pairing f (w.act f)) := by
  have same (g : G → ℝ) : (BuildWalk.step m).ex g = w.mean g := by
    rw [step_ex, moving_ex, wait, step]
  have idcorr : corr f f (1 : G) = Babai.energy f := by
    simp only [corr, one_smul, Babai.energy, sq]
  have invcorr : (m.ex fun h => corr f f h⁻¹) = m.ex (corr f f) :=
    m.ex_congr (corr_inv f f)
  rw [displacement, pairing_as_ex same, step_ex, moving_ex, idcorr, invcorr]
  ring

end General

variable {n p : ℕ} {S B : Finset (A n)} {R r : ℝ}

abbrev mix (S : Finset (A n)) (R : ℝ) {r : ℝ} (μ : Babai.Law (ball S r)) :=
  half (words S R) (JointWords.words μ)

variable {μ : Babai.Law (ball S r)} {w v : Babai.Law B}

theorem support (hR : 0 ≤ R) (hr : 0 ≤ r) :
    (mix S R μ).support ⊆ ball S (R + r) := by
  classical
  apply half_support
  · intro g hg
    have hb := (Finset.ext_iff.mp (support_unifOn (ball S R) ⟨1,one_ball _ _⟩) g).mp hg
    exact ball_mono (le_add_of_nonneg_right hr) hb
  · refine Finset.Subset.trans ?_ (ball_mono (S := S) (le_add_of_nonneg_left hR : r ≤ R + r))
    intro g hg
    by_contra h
    apply Law.mem_support.mp hg
    exact (Law.mass_ofFinset (ball S r) μ.weight (fun a _ => μ.weight_nonneg a)
      μ.sum_weight g).trans (ite_eq_right h)

theorem action {X : Type*} [Fintype X] [MulAction (A n) X]
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f = ((mix S R μ).ex f + (mix S R μ).ex (fun h => f h⁻¹))/2)
    (f : X → ℝ) :
    ((words S R).ex fun h => ∑ x, (f (h • x) - f x)^2) +
      (μ.mean fun h => ∑ x, (f (h • x) - f x)^2) =
        8 * (Babai.energy f - Babai.pairing f (w.act f)) := by
  have h := lazy_form (m := mix S R μ) wait step f
  rw [mix, half_ex, JointWords.words_ex] at h
  linarith only [h]

theorem defect
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (step : ∀ f, v.mean f = ((mix S R μ).ex f + (mix S R μ).ex (fun h => f h⁻¹))/2)
    (f : Tuples n (p+1) → ℝ) :
    (words S R).ex (Coord.dev f) + μ.mean (Coord.dev f) =
      8 * (Babai.energy f - Babai.pairing f (w.act f)) :=
  action (S := S) (R := R) (μ := μ) wait step f

end Diameter250.Faster.Independent.LazyDefect
end

/- Sharper/PowerBase.lean -/
/-! Shared notation for the single short walk in Sections 2 and 3. -/
noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.PowerBase
open BuildWalk

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

def conv (μ ν : Law G) : Law G :=
  μ.bind fun g => ν.map fun h => g * h

def walk (μ : Law G) : ℕ → Law G
  | 0 => Law.pure 1
  | j+1 => conv μ (walk μ j)

def Symm (μ : Law G) : Prop :=
  ∀ f : G → ℝ, μ.ex (fun g => f g⁻¹) = μ.ex f

def D (μ : Law G) (f : X → ℝ) : ℝ :=
  Babai.energy f - μ.ex (corr f f)

def Gap (μ : Law G) (X : Type*) [Fintype X] [MulAction G X] (d : ℝ) : Prop :=
  ∀ f : X → ℝ, (∑ x, f x) = 0 → d * Babai.energy f ≤ D μ f

def M (ζ τ : Law G) : Law G := half (Law.pure 1) (half ζ τ)
def W₀ (b V : Law G) : Law G := step (half b V)
def W₁ (b V : Law G) : Law G := step (conv b V)

theorem conv_ex (μ ν : Law G) (f : G → ℝ) :
    (conv μ ν).ex f = μ.ex (fun g => ν.ex (fun h => f (g * h))) := by
  simp only [conv, Law.ex_bind, Law.ex_map]

theorem displacement (μ : Law G) (f : X → ℝ) :
    (μ.ex fun h => ∑ x, (f (h • x) - f x)^2) = 2 * D μ f :=
  LazyDefect.displacement μ f

theorem D_nonneg (μ : Law G) (f : X → ℝ) : 0 ≤ D μ f := by
  have h : 0 ≤ μ.ex (fun h => ∑ x, (f (h • x) - f x)^2) :=
    μ.ex_nonneg _ fun _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [displacement] at h
  linarith

end Diameter250.Faster.Independent.PowerBase
end

/- Sharper/WeightedWalk.lean -/
/-! Present the same weighted walk as a finite distribution and as a linear mean.
The ambient set for the mean is the whole alternating group. All information
about word length stays with the support of the original distribution. -/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.WeightedWalk
open BuildWalk (step moving reversible dominates step_ex moving_ex pairing_as_ex)

variable {n t : ℕ} {d : ℝ}

/-- Symmetrise and insert a half wait without changing the chosen walk. -/
theorem build (ν : Law (A n)) :
    ∃ w v : Babai.Law (univ : Finset (A n)),
      (∀ f, (step ν).ex f = w.mean f) ∧
      (∀ f, (step ν).ex (fun h => f h⁻¹) = (step ν).ex f) ∧
      (∀ h, ν.mass h ≤ 4 * (step ν).mass h) ∧
      (∀ f, w.mean f = (f 1 + v.mean f)/2) ∧
      (∀ f, v.mean f = (ν.ex f + ν.ex (fun h => f h⁻¹))/2) :=
  ⟨(RandomPrefix.asMean (step ν)).enlarge (subset_univ _),
    (RandomPrefix.asMean (moving ν)).enlarge (subset_univ _),
    fun _ => rfl, reversible ν, dominates ν, step_ex ν, moving_ex ν⟩

/-- The upper Rayleigh bound alone gives the same Dirichlet gap. -/
theorem gap {W : Law (A n)} {B : Finset (A n)} {w : Babai.Law B}
    (same : ∀ f, W.ex f = w.mean f) (best : Opening.Maximal w t d) :
    PowerBase.Gap W (Tuples n t) d := by
  intro f hf
  rw [PowerBase.D, ← pairing_as_ex same f f]
  linarith only [best.1 f hf]

/-- All tuple lengths use one fixed walk, including the waiting step. -/
theorem buildW₁ (b V : Law (A n)) :
    ∃ w v : Babai.Law (univ : Finset (A n)),
      (∀ f, (PowerBase.W₁ b V).ex f = w.mean f) ∧
      PowerBase.Symm (PowerBase.W₁ b V) ∧
      (∀ h, (PowerBase.conv b V).mass h ≤ 4 * (PowerBase.W₁ b V).mass h) ∧
      (∀ f, w.mean f = (f 1 + v.mean f)/2) ∧
      (∀ f, v.mean f = ((PowerBase.conv b V).ex f +
        (PowerBase.conv b V).ex (fun h => f h⁻¹))/2) ∧
      ∀ t d, Opening.Maximal w t d → PowerBase.Gap (PowerBase.W₁ b V) (Tuples n t) d := by
  obtain ⟨w,v,same,rev,dom,wait,move⟩ := build (PowerBase.conv b V)
  exact ⟨w,v,same,rev,dom,wait,move,fun _ _ best => gap same best⟩


end Diameter250.Faster.Independent.WeightedWalk
end

/- Sharper/WeightedForward.lean -/
/-! The forward law for independent words, with arbitrary first marginal. -/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN

namespace Diameter250.Faster.Independent.WeightedForward
open JointWords (words words_ex)

variable {n : ℕ} {B : Finset (A n)}

/-- Sample the auxiliary word first so that the same draw can be used in both rows. -/
def forward (b : Law (A n)) (μ : Babai.Law B) : Law (A n) :=
  (words μ).bind fun v => b.map fun g => g * v

theorem forward_eq (b : Law (A n)) (μ : Babai.Law B) :
    forward b μ = PowerBase.conv b (words μ) := by
  apply Law.ext'
  intro f
  simp only [forward, Law.ex_bind, Law.ex_map, PowerBase.conv_ex]
  exact Law.ex_comm (words μ) b (fun v g => f (g * v))

lemma forward_ex (b : Law (A n)) (μ : Babai.Law B) (f : A n → ℝ) :
    (forward b μ).ex f = b.ex (fun g => μ.mean fun v => f (g * v)) := by
  rw [forward_eq, PowerBase.conv_ex]
  exact Law.ex_congr b fun g => words_ex μ (fun v => f (g * v))

end Diameter250.Faster.Independent.WeightedForward
end

/- Sharper/WeightedMove.lean -/
/-! The movement and diagonal estimates for a weighted law in a word ball. -/

noncomputable section
open Real Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Diameter250.Faster.Independent.WeightedMove

variable {n u : ℕ} {S : Finset (A n)} {R : ℝ} {b : Law (A n)}

theorem moving_nat (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (supp : b.support ⊆ ball S R) :
    ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      n ≤ 5 * (h⁻¹ * g).val.support.card := by
  intro g hg h hh diff
  rw [two_mul] at len
  have bound := mem_ball_mul hR hR (mem_ball_inv (supp hh)) (supp hg)
  exact (move (h⁻¹ * g) (ball_mono len bound)
    (fun e => diff (inv_mul_eq_one.mp e).symm)).le

theorem moving (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (supp : b.support ⊆ ball S R) :
    ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹ * g).val.support.card : ℝ) := by
  intro g hg h hh diff
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5), mul_comm]
  exact_mod_cast moving_nat move hR len supp g hg h hh diff

/-- For at most n^u occupied fibres, a bound on each source atom
suffices to make the probability of exact resampling at most 1/6. -/
theorem matching {m K x : ℝ} (hn : 2 ≤ n) (hm : m ≤ exp (-K/10))
    (hu : (u : ℝ) ≤ (n:ℝ)^x/(30*log (n:ℝ))) (hx : (n:ℝ)^x ≤ K)
    (hK : 30 ≤ K) : (n:ℝ)^u * m ≤ 1/6 := by
  have one : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have lp := Real.log_pos one
  have budget := (le_div_iff₀ (by positivity : 0 < 30 * log (n:ℝ))).mp hu
  have six : (6:ℝ) ≤ exp 2 := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h : (5:ℝ)/2 ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact (show (6:ℝ) ≤ 5/2 * (5/2) by norm_num).trans
      (mul_le_mul h h (by norm_num) (Real.exp_pos _).le)
  calc
    _ ≤ (n:ℝ)^u * exp (-K/10) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = exp ((u:ℝ)*log (n:ℝ) + -K/10) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans one)]
    _ ≤ exp (-2) := Real.exp_le_exp.mpr (by linarith only [budget,hx,hK])
    _ ≤ 1/6 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) six


end Diameter250.Faster.Independent.WeightedMove
end

/- Sharper/WeightedGap.lean -/
/-!
The growing-degree step of §3 of Smaller balls. The atom bound is used
only for the probability of resampling the original word. The same
weighted walk W₁ acts at every level. The comparison with the short
walk can therefore be made after this induction.
-/
noncomputable section
open Real Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.WeightedGap
open PowerBase

variable {n k t u : ℕ} {B : Finset (A n)} {μ : Babai.Law B}
  {b V : Law (A n)} {m η : ℝ}


theorem gap_power {a : ℝ} (hn : 100 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n)
    (kt : k < t) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (low : a+4 ≤ 9*(k:ℝ)) (price : 2*(a+5) ≤ ((k:ℝ)-1)*η)
    (cost : 8*((t:ℝ)-k)*(84*(n:ℝ)^(3-a)) ≤ 1)
    (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : μ.Mixes (Tuples n k) (precision n k)) :
    Gap (W₁ b (JointWords.words μ)) (Tuples n t) (1/896) := by
  have product : WeightedBase.forward b μ = conv b (JointWords.words μ) :=
    WeightedForward.forward_eq b μ
  rw [W₁, ← product]
  obtain ⟨w,v,same,rev,dom,wait,movingPart⟩ := WeightedWalk.build (WeightedBase.forward b μ)
  obtain ⟨gap,best⟩ := Opening.spectrum same rev
  have first : 1/8 ≤ gap k := by
    have ep : precision n k ≤ 3/4 :=
      (precision_small (by omega) (by omega)).trans (by norm_num)
    rw [show (1/8:ℝ) = (1-3/4)/2 by norm_num]
    exact OpenGap.le_gap
      (OpenGap.opening_of_damps (by norm_num : (0:ℝ) ≤ 3/4) (mix.weaken ep).damps
        (WeightedForward.forward_ex b μ) wait movingPart) (best k (by omega) (by omega)).2
  have rows (p : ℕ) (kp : k ≤ p) (pt : p < t) (hd : 0 ≤ gap p) :
      min (1/448) ((1-4*(84*(n:ℝ)^(3-a)))*gap p) ≤ gap (p+1) := by
    have rat : (p:ℝ)/u ≤ (n:ℝ)^(-η) :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr pt.le) (Nat.cast_nonneg u)).trans ratio
    exact WeightedStep.step_power (by omega) third matching bound moving hk kn mix (by omega)
      (pt.trans tu) low price rat hd (WeightedRows.make_rows same rev dom (by omega) (by omega)
        (best p (by omega) (by omega)) (best (p+1) (by omega) (by omega)))
  have chain := GapChain.uniform_budget (by norm_num : (0:ℝ) ≤ 1/448)
    (by norm_num : (0:ℝ) ≤ 1/8) kt.le first (by positivity) cost rows
  have lower : 1/896 ≤ gap t :=
    (show (1:ℝ)/896 ≤ min (1/8) (1/448)/2 by norm_num).trans chain
  intro f hf
  exact (mul_le_mul_of_nonneg_right lower (Babai.energy_nonneg f)).trans
    (WeightedWalk.gap same (best t (by omega) (by omega)) f hf)

/-- At a = 5 the exceptional proportion is at most 84/n².
This is enough for all t ≤ n as soon as n ≥ 672. -/
theorem gap (hn : 672 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n) (kt : k < t) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (price : 20 ≤ ((k:ℝ)-1)*η) (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : μ.Mixes (Tuples n k) (precision n k)) :
    Gap (W₁ b (JointWords.words μ)) (Tuples n t) (1/896) := by
  have two : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  refine gap_power (a:=5) (by omega) hk kn kt tu third matching bound moving
    (by linarith only [two]) (by linarith only [price]) ?_ ratio mix
  have big : 672 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith only [big]
  have upper : (t:ℝ)-k ≤ (n:ℝ) :=
    (sub_le_self _ (Nat.cast_nonneg k)).trans (Nat.cast_le.mpr (by omega))
  rw [show (3:ℝ)-5 = -2 by norm_num, rpow_neg pos.le, rpow_ofNat, ← div_eq_mul_inv,
    ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [upper, mul_le_mul_of_nonneg_right big pos.le]

/-- The same statement with both factors given directly as finite laws. -/
theorem gap_law (hn : 672 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n) (kt : k < t) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (price : 20 ≤ ((k:ℝ)-1)*η) (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k)) :
    Gap (W₁ b V) (Tuples n t) (1/896) := by
  have eq : JointWords.words (RandomPrefix.asMean V) = V :=
    Law.ext' fun f => JointWords.words_ex (RandomPrefix.asMean V) f
  have h := gap hn hk kn kt tu third matching bound moving price ratio mix
  rwa [eq] at h

/-- The identical walk works at every smaller degree, including the opening block. -/
theorem through (hn : 672 ≤ n) (hk : 2 ≤ k) (kn : k+2 ≤ n) (tu : t < u)
    (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (price : 20 ≤ ((k:ℝ)-1)*η) (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η)) (mix : (RandomPrefix.asMean V).Mixes (Tuples n k) (precision n k)) :
    ∀ j ≤ t, Gap (W₁ b V) (Tuples n j) (1/896) := by
  intro j hj
  rcases le_or_gt j k with small | large
  · obtain ⟨w,v,same,_,_,wait,move⟩ := WeightedWalk.build (conv b V)
    have ep : precision n k ≤ 3/4 :=
      (precision_small (by omega) (by omega)).trans (by norm_num)
    have ex : ∀ f, (conv b V).ex f = b.ex
        (fun g => (RandomPrefix.asMean V).mean fun h => f (g*h)) := conv_ex b V
    intro f hf
    have r := OpenGap.opening_of_damps (by norm_num : (0:ℝ) ≤ 3/4)
      ((marginal mix kn small).weaken ep).damps ex wait move f hf
    rw [BuildWalk.pairing_as_ex same] at r
    rw [D, W₁]
    linarith only [r, Babai.energy_nonneg f]
  · exact gap_law hn hk kn large (hj.trans_lt tu) third matching bound moving price
      ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg u)).trans ratio) mix

end Diameter250.Faster.Independent.WeightedGap
end
