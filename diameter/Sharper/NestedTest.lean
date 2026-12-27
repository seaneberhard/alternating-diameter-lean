import Reduction.Nested
import Shared.Probability.Product

/-!
The resampling step of the large ball proof. Take K U to be the joint
law of the pair (b,b') resampled over U, and g (b,b') = (b'⁻¹ b).val.
For this choice the test is definitionally RandomPrefix.arrow, and
Exceptional.exceptional_tuples can use comparison directly. Only the
two fixed images v x and v y are queried after the set U has been given.
No independence of the resampled pair from U is required.
-/
noncomputable section
set_option maxHeartbeats 240000
open Babai.Alt Babai.Cube Finset Real
namespace Diameter250.Faster.Independent.NestedTest

variable {n k p u : ℕ} {B : Finset (A n)} {μ : Babai.Law B}
  {I : Type*} (K : Finset (Fin n) → Law I) (g : I → Sym n)

/-- Conditional probability for the conjugated relative word. -/
def test (x y : Fin n) (U : Finset (Fin n)) (v : Sym n) : ℝ :=
  (K U).pr (fun i => (v⁻¹ * g i * v) x = y)

lemma test_eq (x y : Fin n) (U : Finset (Fin n)) (v : Sym n) :
    test K g x y U v = (K U).pr (fun i => g i (v x) = v y) :=
  Law.pr_congr _ (fun _ => v.symm_apply_eq)

lemma queries (x y : Fin n) (U : Finset (Fin n)) :
    Queries {x,y} (test K g x y U) := by
  intro v w hv
  rw [test_eq,test_eq,hv x (by simp),hv y (by simp)]

/-- The preimage under b' disappears when testing one arrow of the pair.
Use K U = Resample.joint (unifOn B hB) (Resample.restrict Subtype.val U). -/
lemma resample_eq (κ : Finset (Fin n) → Law (A n × A n))
    (x y : Fin n) (U : Finset (Fin n)) (v : Sym n) :
    test κ (fun t => t.2.val⁻¹ * t.1.val) x y U v =
      (κ U).pr (fun t => t.1.val (v x) = t.2.val (v y)) := by
  rw [test_eq]
  exact Law.pr_congr _ (fun t => t.2.val.symm_apply_eq)

def actual (μ : Babai.Law B) (u : ℕ) (P : Finset (Fin n)) (x y : Fin n) : ℝ :=
  avg (above u P) (fun D => μ.mean fun v => test K g x y (Nest.rename v.val D) v.val)

def haar (u : ℕ) (P : Finset (Fin n)) (x y : Fin n) : ℝ :=
  avg (above u P) (fun D => (randomPerm n).mean fun v => test K g x y (Nest.rename v D) v)

/-- A single fixed pair costs two queries, hence degree k - 1 is available. -/
theorem comparison (r : Nest.Range n k p u (k-1))
    (mix : μ.Mixes (Tuples n k) (precision n k)) (x y : Fin n) :
    avg (layer (Fin n) p) (fun P => |actual K g μ u P x y - haar K g u P x y|) ≤
      Nest.rate n k p u (k-1) := by
  have card : ({x,y} : Finset (Fin n)).card ≤ 2 := card_le_two
  have size (U : Finset (Fin n)) (v : Sym n) : |test K g x y U v| ≤ (n:ℝ) := by
    rw [test,abs_of_nonneg ((K U).pr_nonneg _)]
    exact ((K U).pr_le_one _).trans (Nat.one_le_cast.mpr (by have := r.large; omega))
  have bound := Nest.larger r mix (by omega : k-1 ≤ k+1-({x,y} : Finset (Fin n)).card)
    (queries K g x y) size
  simpa only [avg,actual,haar,Nest.discrepancy,sum_sub_distrib,mul_sub] using bound

/-- The rate calculation with variable degree, target exponent and
separation between the prefix and resampling exponents. -/
theorem rate_bound {a σ : ℝ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-σ))
    (low : a + 4 ≤ 9*(k:ℝ)) (high : 2*(a+5) ≤ σ*((k:ℝ)-1)) :
    Nest.rate n k p u (k-1) ≤ 2*(n:ℝ)^(-a) := by
  have hn1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hk1 : 1 ≤ k := by omega
  rw [Nest.rate,mul_add,two_mul]
  apply add_le_add
  · rw [precision,← rpow_natCast,← rpow_natCast,← rpow_natCast,
      ← rpow_neg np.le,← rpow_add np,← rpow_add np]
    apply rpow_le_rpow_of_exponent_le hn1
    rw [Nat.cast_sub hk1]
    push_cast
    linarith only [low]
  · apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt ratio) (k-1))
      (by positivity : 0 ≤ (n:ℝ)^5)).trans
    rw [sqrt_eq_rpow,← rpow_mul np.le,← rpow_mul_natCast np.le,← rpow_natCast,
      ← rpow_add np]
    apply rpow_le_rpow_of_exponent_le hn1
    rw [Nat.cast_sub hk1]
    push_cast
    linarith only [high]


/-- The parameters used in the large-ball proof. -/
theorem large_ball (r : Nest.Range n 8000 p u 7999)
    (mix : μ.Mixes (Tuples n 8000) (precision n 8000))
    (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-(1/100:ℝ))) (x y : Fin n) :
    avg (layer (Fin n) p) (fun P => |actual K g μ u P x y - haar K g u P x y|) ≤
      2*(n:ℝ)^(-(34:ℝ)) := by
  exact (comparison K g (k:=8000) r mix x y).trans
    (rate_bound (k:=8000) (by have := r.large; omega) (by norm_num) ratio
      (by norm_num) (by norm_num))

/-- For u ≥ n^(a+1/400), p ≤ n^a, multiplying by the Markov and union
factor 42 n³ gives 84/n per level, summable through o(n) levels. This
reduces u in the nested transition only, not in the grid argument. -/
theorem smaller_u {a : ℝ} (r : Nest.Range n 8000 p u 7999)
    (mix : μ.Mixes (Tuples n 8000) (precision n 8000))
    (hp : (p:ℝ) ≤ (n:ℝ)^a) (hu : (n:ℝ)^(a+1/400) ≤ (u:ℝ)) (x y : Fin n) :
    avg (layer (Fin n) p) (fun P => |actual K g μ u P x y - haar K g u P x y|) ≤
      2*(n:ℝ)^(-(4:ℝ)) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by have := r.large; omega)
  have ratio : (p:ℝ)/u ≤ (n:ℝ)^(-(1/400:ℝ)) := by
    apply (div_le_div₀ (by positivity) hp (by positivity) hu).trans
    rw [← rpow_sub np,show a-(a+1/400) = -(1/400:ℝ) by ring]
  exact (comparison K g (k:=8000) r mix x y).trans
    (rate_bound (k:=8000) (by have := r.large; omega) (by norm_num) ratio
      (by norm_num) (by norm_num))


/-- Using the unit bound of the test before Nest.cost removes three
powers of n from the high-degree term and allows arbitrary precision ε. -/
theorem comparison_penalty {ε : ℝ} (r : Nest.Range n k p u (k-1)) (he : 0 ≤ ε)
    (mix : μ.Mixes (Tuples n k) ε) (x y : Fin n) :
    avg (layer (Fin n) p) (fun P => |actual K g μ u P x y - haar K g u P x y|) ≤
      penalty n p u (k-1) (ε*(2*1)) (2*1) := by
  have card : ({x,y} : Finset (Fin n)).card ≤ 2 := card_le_two
  have size (U : Finset (Fin n)) (v : Sym n) : |test K g x y U v| ≤ 1 := by
    rw [test,abs_of_nonneg ((K U).pr_nonneg _)]
    exact (K U).pr_le_one _
  have low := Nest.low_queries mix r.hk (r.pos.trans r.ab) r.bn he
    (by omega : k-1 ≤ k+1-({x,y} : Finset (Fin n)).card) r.degree (queries K g x y) size
  have bound := down_average r.pos r.ab (by rw [Fintype.card_fin]; exact r.bn)
    (Nest.magnitude μ size) (by positivity) low
  rw [Fintype.card_fin] at bound
  simpa only [avg,actual,haar,Nest.discrepancy,sum_sub_distrib,mul_sub] using bound

theorem tight_rate {a σ ε : ℝ} (hn : 1 ≤ n) (hk : 2 ≤ k) (he : 0 ≤ ε)
    (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-σ)) (low : ε ≤ (n:ℝ)^(-((k:ℝ)+a+2)))
    (high : 2*(a+2) ≤ σ*((k:ℝ)-1)) :
    penalty n p u (k-1) (ε*(2*1)) (2*1) ≤ 24*(n:ℝ)^(-a) := by
  have hn1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hk1 : 1 ≤ k := by omega
  have low' : (n:ℝ)^3 * ((n:ℝ)^(k-1)*ε) ≤ (n:ℝ)^(-a) := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low
      (by positivity : 0 ≤ (n:ℝ)^(k-1))) (by positivity : 0 ≤ (n:ℝ)^3)).trans
    rw [← rpow_natCast,← rpow_natCast,← rpow_add np,← rpow_add np]
    apply rpow_le_rpow_of_exponent_le hn1
    rw [Nat.cast_sub hk1]
    push_cast
    linarith
  have high' : (n:ℝ)^2 * (√((p:ℝ)/u))^(k-1) ≤ (n:ℝ)^(-a) := by
    apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt ratio) (k-1))
      (by positivity : 0 ≤ (n:ℝ)^2)).trans
    rw [sqrt_eq_rpow,← rpow_mul np.le,← rpow_mul_natCast np.le,← rpow_natCast,
      ← rpow_add np]
    apply rpow_le_rpow_of_exponent_le hn1
    rw [Nat.cast_sub hk1]
    push_cast
    linarith only [high]
  have up : (n:ℝ)+1 ≤ 2*n := by linarith
  unfold penalty
  calc
    _ ≤ (2*(n:ℝ))^2 * (ε*(2*1) * (2*n*(n:ℝ)^(k-1)) + (√((p:ℝ)/u))^(k-1)*(2*1)) := by
      gcongr <;> exact up
    _ ≤ _ := by linarith only [low',high']

/-- With the weighted exceptional estimate, an exponent gap of 1/799
already gives a summable loss at degree 8000 for sublinear levels. -/
theorem tighter_u {ε : ℝ} (r : Nest.Range n 8000 p u 7999)
    (mix : μ.Mixes (Tuples n 8000) ε) (he : 0 ≤ ε)
    (hε : ε ≤ (n:ℝ)^(-(8005:ℝ))) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-(1/799:ℝ)))
    (x y : Fin n) :
    avg (layer (Fin n) p) (fun P => |actual K g μ u P x y - haar K g u P x y|) ≤
      24*(n:ℝ)^(-(3:ℝ)) := by
  apply (comparison_penalty K g (k:=8000) r he mix x y).trans
  exact tight_rate (k:=8000) (by have := r.large; omega) (by norm_num)
    he ratio (by rw [show (↑(8000:ℕ):ℝ)+3+2 = 8005 by norm_num]; exact hε) (by norm_num)


end Diameter250.Faster.Independent.NestedTest
end
