import Radius.Penalty
import Radius.Slice

/-! Explicit scale choices and the quantitative determinant bound. -/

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

variable {x y u w c H : ℝ}

lemma exp_sum_bound (hx : 1 ≤ x) (hu : u + x ≤ w) (hy : y + x ≤ w) :
    exp u + exp y ≤ exp w := by
  have h1 : 2 ≤ exp x := by linarith [Real.add_one_le_exp x]
  have h2 := Real.exp_le_exp.mpr hu
  have h3 := Real.exp_le_exp.mpr hy
  rw [exp_add] at h2 h3
  linarith only [h2,h3,mul_le_mul_of_nonneg_left h1 (exp_pos u).le,
    mul_le_mul_of_nonneg_left h1 (exp_pos y).le]

lemma exp_coeff (hc : c ≤ exp x) (hu : x + u ≤ y) : c * exp u ≤ exp y :=
  (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
    (by rw [←exp_add]; exact Real.exp_le_exp.mpr hu)

lemma large_exp (hx : 100 ≤ x) : 100 ≤ exp x := by linarith [Real.add_one_le_exp x]

lemma letter_bound (h : Marking S) (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1)
    {B : ℝ} (hB : 1 ≤ B) (hc : (S.card : ℝ) ≤ B) :
    ∀ s ∈ S, ‖a.delta v s‖ ≤ B := by
  intro s hs
  apply le_of_sq_le_sq _ (by linarith)
  exact (le_card_avg h (fun t _ => sq_nonneg ‖a.delta v t‖) hs).trans
    ((mul_le_of_le_one_right (Nat.cast_nonneg _) hen).trans (hc.trans (by nlinarith)))

lemma delta_mul (v : E) (g k : G) :
    ‖a.delta v (g*k)‖ ≤ ‖a.delta v k‖+‖a.delta v g‖ := by
  rw [cocycle,add_comm]
  exact norm_add_le_of_le (a.norm_le _ _) le_rfl

lemma word_bound {B : ℝ} (hs : ∀ t ∈ S, t⁻¹ ∈ S) (hB : 0 ≤ B)
    (h : ∀ t ∈ S, ‖a.delta v t‖ ≤ B) (hR : 0 ≤ R) {g : G} (hg : g ∈ ball S R) :
    ‖a.delta v g‖ ≤ R * B := by
  obtain ⟨w,hw,hl,rfl⟩ := (mem_ball_iff hR).mp hg
  apply le_trans _ (mul_le_mul_of_nonneg_right hl hB)
  clear hg hl
  induction w with
  | nil => simp [delta_one]
  | cons t w ih =>
    rw [List.forall_mem_cons] at hw
    have ht : t ∈ S := hw.1.elim id (fun h => inv_inv t ▸ hs _ h)
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact (delta_mul a v _ _).trans (add_le_add (ih hw.2) (h _ ht))

def horizon (x : ℝ) := ⌊exp (42*x)⌋₊ + 1

lemma horizon_lower (hx : 100 ≤ x) :
    exp (41*x)*log (exp (41*x)) ≤ (horizon x : ℝ) := by
  rw [horizon,Nat.cast_succ,Real.log_exp]
  refine le_trans ?_ (Nat.lt_floor_add_one _).le
  have big : 41*x ≤ exp x := by
    have h := Real.pow_div_factorial_le_exp x (by linarith) 2
    norm_num [Nat.factorial] at h
    nlinarith
  rw [mul_comm]
  exact exp_coeff big (by linarith)

lemma horizon_upper (hx : 100 ≤ x) : (horizon x : ℝ) ≤ exp (43*x) := by
  rw [horizon,Nat.cast_succ]
  exact (add_le_add (Nat.floor_le (exp_pos _).le) (exp_zero.symm.le)).trans
    (exp_sum_bound (x:=x) (by linarith) (by linarith) (by linarith))

lemma radius_room (hx : 100 ≤ x) :
    (exp x/exp (-218*x))^2 + (horizon x : ℝ) ≤ exp (440*x) := by
  rw [←exp_sub,sq,←exp_add]
  exact (add_le_add le_rfl (horizon_upper hx)).trans
    (exp_sum_bound (x:=x) (by linarith) (by linarith) (by linarith))

lemma upper_barrier (hx : 100 ≤ x) :
    exp (-218*x) * ((exp (44*x))^2 + (horizon x : ℝ)) ≤ exp (-129*x) := by
  rw [sq,←exp_add,mul_add,←exp_add]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (horizon_upper hx)
    (exp_pos (-218*x)).le)).trans ?_
  rw [←exp_add]
  exact exp_sum_bound (x:=x) (by linarith) (by linarith) (by linarith)

lemma covariance_budget (hx : 100 ≤ x) :
    exp (122*x) * (2*exp (-129*x)*exp (46*x) +
      5*(horizon x : ℝ)*exp (46*x)*exp (-216*x)) ≤ exp (41*x) := by
  have h1 : 2*exp (-129*x)*exp (46*x) ≤ exp (-82*x) := by
    rw [mul_assoc,←exp_add]
    exact exp_coeff (x:=x) (by linarith [large_exp hx]) (by linarith)
  have h2 : 5*(horizon x : ℝ)*exp (46*x)*exp (-216*x) ≤ exp (-126*x) := by
    have hb : 5*(horizon x : ℝ) ≤ exp (44*x) :=
      (mul_le_mul_of_nonneg_left (horizon_upper hx) (by norm_num : (0:ℝ) ≤ 5)).trans
        (exp_coeff (x:=x) (by linarith [large_exp hx]) (by linarith))
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb
      (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [←exp_add,←exp_add,exp_le_exp]
    linarith
  have h3 : exp (-82*x) + exp (-126*x) ≤ exp (-81*x) :=
    exp_sum_bound (x:=x) (by linarith) (by linarith) (by linarith)
  refine (mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans h3) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

def covariance (S : Finset G) (v : E) (x : ℝ) :=
  a.geometric S v (exp (41*x)) (horizon x)

lemma det_bound (h : Marking S) (hx : 100 ≤ x)
    (hc : (S.card : ℝ) ≤ exp x) (hH : 1 ≤ H) (hP : 4*H ≤ exp x)
    (hv : ((ball S (exp (440*x))).card : ℝ) ≤ exp H)
    (hen : avg S (fun s => ‖a.delta v s‖^2) ≤ 1)
    (hd : ‖a.step S v-v‖ ≤ exp (-218*x))
    {ι : Type*} [Fintype ι] {e : ι → E} (he : Orthonormal ℝ e)
    (hdiag : ∀ z, covariance a S v x z = ∑ i, covariance a S v x (e i)*⟪e i,z⟫^2) :
    (∑ i, log (1+exp (122*x)*covariance a S v x (e i))) ≤ 2*H+3 := by
  have ht : 1 ≤ exp (41*x) := Real.one_le_exp (by linarith)
  have hb : 3 ≤ exp x := by linarith [large_exp hx]
  refine geometric_logdet a h hH hv hen ht (exp_pos _) hP (radius_room hx)
    ?_ (upper_barrier hx) ?_ ?_ ?_ (exp_pos _).le (covariance_budget hx) he hdiag
  · intro g hg
    refine (word_bound a h.symm (exp_pos _).le (letter_bound a h hen
      (by linarith : 1 ≤ exp x) hc) (Nat.cast_nonneg _) hg).trans ?_
    refine (mul_le_mul_of_nonneg_right (horizon_upper hx) (exp_pos _).le).trans ?_
    rw [←exp_add,exp_le_exp]; linarith
  · rw [mul_assoc,← exp_add]
    exact exp_coeff hb (by linarith)
  · rw [exp_le_exp]; linarith
  · refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 3 * exp x)).trans ?_
    rw [mul_assoc,← exp_add]
    exact exp_coeff hb (by linarith)

end Babai
