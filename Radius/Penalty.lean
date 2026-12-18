import Radius.Frame
import Radius.Energies

/-! Selection of a local maximum and its tested direction. -/

open scoped Pointwise
open Real Vtlean.NonVN
noncomputable section
namespace Babai
universe u
variable {G : Type u} [Group G] {S : Finset G} {R r b : ℝ}

open scoped RealInnerProductSpace
open Vtlean.NonVN.Marking
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (a : Rotation G E) {v z : E}

variable {α D H P t A M ε K : ℝ} {m : ℕ}

def centre (v : E) (α : ℝ) (g : G) := (2*α) • a.delta v g
def direction (v z : E) (α : ℝ) (g : G) := a.act g⁻¹ (z-centre a v α g)

lemma direction_pair (v z w : E) (α : ℝ) (g : G) :
    ⟪direction a v z α g,w⟫ = ⟪z,a.act g w⟫ - 2*α*⟪a.delta v g,a.act g w⟫ := by
  rw [direction,← a.pair,centre,inner_sub_left,real_inner_smul_left]

lemma direction_abs {g : G} {w : E} (hα : 0 < α)
    (hn : α*‖a.delta v g‖ ≤ P) (hw : |⟪z,a.act g w⟫| ≤ P*‖w‖) :
    |⟪direction a v z α g,w⟫| ≤ 3*P*‖w‖ := by
  rw [direction_pair]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*α)]
  have h := abs_real_inner_le_norm (a.delta v g) (a.act g w)
  rw [a.preserves] at h
  have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*α)
  linarith only [hw,hm,mul_le_mul_of_nonneg_right hn (norm_nonneg w)]

/-- Maximisation over pairs (length budget, group element) removes any
need to choose a particular shortest word. -/
theorem select_centre (hα : 0 < α) (hP : 0 ≤ P)
    (hroom : (P/α)^2 + m ≤ R)
    (htest : ∀ x ∈ ball S R, |⟪z,a.delta v x⟫| ≤ P * ‖a.delta v x‖) :
    ∃ g ∈ ball S R, α*‖a.delta v g‖ ≤ P ∧
      ∀ x ∈ ball S m, g*x ∈ ball S R ∧
        ⟪direction a v z α g,a.delta v x⟫ ≤ α * (‖a.delta v x‖^2 + m) := by
  classical
  let W := ((Finset.range (⌊R⌋₊+1)) ×ˢ ball S R).filter
    (fun u : ℕ × G => u.2 ∈ ball S u.1)
  let F (u : ℕ × G) := ⟪z,a.delta v u.2⟫ - α*(‖a.delta v u.2‖^2+u.1)
  have hw : (0,1) ∈ W := by simp [W,one_ball]
  obtain ⟨⟨n,g⟩,hg,hmax⟩ := Finset.exists_max_image W F ⟨_,hw⟩
  have hg' : g ∈ ball S R := (Finset.mem_product.mp (Finset.mem_filter.mp hg).1).2
  have hg'' : g ∈ ball S n := (Finset.mem_filter.mp hg).2
  have h0 := hmax _ hw
  simp only [F,delta_one,inner_zero_right,norm_zero,Nat.cast_zero] at h0
  have h1 := (le_abs_self _).trans (htest g hg')
  have h2 : α * ‖a.delta v g‖^2 ≤ P * ‖a.delta v g‖ := by
    linarith only [h0,h1,mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) n)]
  have hn : α * ‖a.delta v g‖ ≤ P := by
    rcases (norm_nonneg (a.delta v g)).eq_or_lt with hz | hp
    · rw [← hz,mul_zero]; exact hP
    rw [sq,← mul_assoc] at h2
    exact le_of_mul_le_mul_right h2 hp
  have hl : ‖a.delta v g‖ ≤ P/α := (le_div_iff₀ hα).mpr (by rwa [mul_comm])
  have hl' : (n:ℝ) ≤ (P/α)^2 := by
    apply le_of_mul_le_mul_left _ hα
    have he : α * (P/α)^2 = P*(P/α) := by field_simp
    rw [he]
    linarith only [h0,h1,mul_le_mul_of_nonneg_left hl hP,
      mul_nonneg hα.le (sq_nonneg ‖a.delta v g‖)]
  refine ⟨g,hg',hn,?_⟩
  intro x hx
  have hnr : ((n+m:ℕ):ℝ) ≤ R := by rw [Nat.cast_add]; linarith
  have hmem : g*x ∈ ball S ((n+m:ℕ) : ℝ) := by
    rw [Nat.cast_add]
    exact mem_ball_mul (Nat.cast_nonneg _) (Nat.cast_nonneg _) hg'' hx
  have hr : 0 ≤ R := (Nat.cast_nonneg _).trans hnr
  have hxy := ball_mono hnr hmem
  have hw' : (n+m,g*x) ∈ W :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_floor_iff hr).mpr hnr)),hxy⟩,hmem⟩
  have h3 := hmax _ hw'
  simp only [F,Nat.cast_add,cocycle,inner_add_right,norm_add_sq_real,a.preserves] at h3
  refine ⟨hxy,?_⟩
  rw [direction_pair]
  linarith only [h3]

def Test (S : Finset G) (R : ℝ) (v : E) : Finset E := by
  classical
  exact ((ball S R ×ˢ ball S R).image (fun p => a.act p.1 (a.delta v p.2))) ∪
    ((ball S R).image (fun g => a.act g (a.step S v-v)))

lemma test_card (v : E) (hH : 1 ≤ H) (hsize : ((ball S R).card : ℝ) ≤ exp H) :
    ((Test a S R v).card : ℝ) ≤ exp (3*H) := by
  classical
  let n := (ball S R).card
  have hc : (Test a S R v).card ≤ n*n+n := by
    unfold Test
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_image_le)
    exact Finset.card_image_le.trans (Finset.card_product _ _).le
  have he : 2 ≤ exp H := by linarith [Real.add_one_le_exp H]
  have he2 := mul_le_mul hsize hsize (Nat.cast_nonneg _) (exp_pos _).le
  have hle : ((ball S R).card : ℝ) ≤ exp H * exp H :=
    hsize.trans (le_mul_of_one_le_left (exp_pos H).le (by linarith))
  have he3 : exp (3*H) = exp H * exp H * exp H := by
    rw [← exp_add,← exp_add]; ring_nf
  rw [he3]
  have hcast : ((Test a S R v).card : ℝ) ≤ (n:ℝ)*n+n := by exact_mod_cast hc
  refine hcast.trans ?_
  unfold n
  linarith only [he2,hle,mul_le_mul_of_nonneg_left he
    (mul_pos (exp_pos H) (exp_pos H)).le]

/-- Passing the tests places the vector in a suitable translated ellipsoid. -/
lemma test_small (h : Marking S)
    (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1) (ht : 1 ≤ t)
    (hα : 0 < α) (hP : 0 ≤ P) (hroom : (P/α)^2 + m ≤ R)
    (hupper : ∀ x ∈ ball S m, ‖a.delta v x‖ ≤ D)
    (hA : α*(D^2+m) ≤ A) (hM : 3*P*D ≤ M) (hAM : A ≤ M)
    (hdrift : 3*P*‖a.step S v-v‖ ≤ ε)
    (htest : ∀ w ∈ Test a S R v, |⟪z,w⟫| ≤ P*‖w‖) :
    ∃ g ∈ ball S R,
      t * a.geometric S v t m (direction a v z α g) ≤ 2*A*M + 5*m*M*ε := by
  classical
  have hc (g x : G) (hg : g ∈ ball S R) (hx : x ∈ ball S R) :
      |⟪z,a.act g (a.delta v x)⟫| ≤ P*‖a.delta v x‖ := by
    have hm : a.act g (a.delta v x) ∈ Test a S R v := by
      unfold Test
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨(g,x),Finset.mem_product.mpr ⟨hg,hx⟩,rfl⟩))
    simpa only [a.preserves] using htest _ hm
  have he (x : G) (hx : x ∈ ball S R) : |⟪z,a.delta v x⟫| ≤ P*‖a.delta v x‖ := by
    simpa only [map_one,one_apply_eq_self] using hc 1 x (one_ball _ _) hx
  obtain ⟨g,hg,hn,hall⟩ := select_centre a hα hP hroom he
  refine ⟨g,hg,supersolution a h hen ht ((by positivity : 0 ≤ α*(D^2+m)).trans hA)
    hAM ?_ ?_ ?_⟩
  · intro x hx
    exact (hall x hx).2.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left
        (pow_le_pow_left₀ (norm_nonneg _) (hupper x hx) 2) _) hα.le).trans hA)
  · intro x hx
    have hmx : (m:ℝ) ≤ R := by linarith [sq_nonneg (P/α)]
    exact (direction_abs a hα hn (hc g x hg (ball_mono hmx hx))).trans
      ((mul_le_mul_of_nonneg_left (hupper x hx) (by positivity)).trans hM)
  · intro x hx
    have hm : a.act (g*x) (a.step S v-v) ∈ Test a S R v := by
      unfold Test
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨g*x,(hall x hx).1,rfl⟩))
    have hw := htest _ hm
    rw [a.preserves,map_mul,mul_apply_eq_comp] at hw
    have hw' := hw.trans (show P*‖a.step S v-v‖ ≤ P*‖a.act x (a.step S v-v)‖ by rw [a.preserves])
    rw [←a.pair]
    exact (direction_abs a hα hn hw').trans (by rw [a.preserves]; exact hdrift)

/-- Geometric log determinant bound. The indexing basis need only diagonalise
the finite-rank energy. The rest of the ambient space may be infinite. -/
theorem geometric_logdet {ι : Type*} [Fintype ι] {e : ι → E}
    (h : Marking S) (hH : 1 ≤ H) (hsize : ((ball S R).card : ℝ) ≤ exp H)
    (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1) (ht : 1 ≤ t)
    (hα : 0 < α) (hP : 4*H ≤ P) (hroom : (P/α)^2 + m ≤ R)
    (hupper : ∀ x ∈ ball S m, ‖a.delta v x‖ ≤ D)
    (hA : α*(D^2+m) ≤ A) (hM : 3*P*D ≤ M) (hAM : A ≤ M)
    (hdrift : 3*P*‖a.step S v-v‖ ≤ ε)
    (hK : 0 ≤ K) (hbudget : K * (2*A*M + 5*m*M*ε) ≤ t)
    (he : Orthonormal ℝ e)
    (hdiag : ∀ z, a.geometric S v t m z =
      ∑ i, a.geometric S v t m (e i) * ⟪e i,z⟫ ^ 2) :
    (∑ i, log (1 + K * a.geometric S v t m (e i))) ≤ 2*H+3 := by
  classical
  have hrot (j : G) : Orthonormal ℝ (fun i => a.act j (e i)) := by
    rw [orthonormal_iff_ite]
    intro i k
    rw [a.inner_preserves]
    exact orthonormal_iff_ite.mp he i k
  have hpos (i : ι) : 0 ≤ K * a.geometric S v t m (e i) :=
    mul_nonneg hK ((a.finite_geometric h v hen ht m).nonneg _)
  refine logdet_frame (Test a S R v) (ball S R) (fun j i => a.act j (e i))
    (fun j _ => hrot j) (centre a v α) _ hpos hH (test_card a v hH hsize) hsize ?_
  intro z hz
  obtain ⟨g,hg,hle⟩ := test_small a (z := z) h hen ht hα (by linarith : 0 ≤ P)
    hroom hupper hA hM hAM hdrift
    (fun w hw => (hz w hw).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _)))
  refine ⟨g,hg,?_⟩
  have hle' : K * a.geometric S v t m (direction a v z α g) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < t)
    rw [mul_one,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hle hK).trans hbudget
  rw [hdiag,Finset.mul_sum] at hle'
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hle'
  intro i _
  have hpair : ⟪a.act g (e i),z - centre a v α g⟫ = ⟪e i,direction a v z α g⟫ := by
    rw [real_inner_comm,a.pair,real_inner_comm,direction]
  rw [hpair,mul_assoc]

end Babai
