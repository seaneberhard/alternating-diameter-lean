import Reduction.Queries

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
