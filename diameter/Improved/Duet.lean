import Improved.ThreeToFour

/-!
# Tests on at most two letters
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


/-- The only randomness needed in the construction. -/
structure Draw (μ : Babai.Law B) : Prop where
  tall : Tall n
  one : ∀ x y : Fin n, (1-1/(n:ℝ))/n ≤ μ.prob (fun g => g.val x = y) ∧
    μ.prob (fun g => g.val x = y) ≤ (1+1/(n:ℝ))/n
  two : ∀ {x y : Fin n}, x ≠ y → ∀ u v : Fin n,
    μ.prob (fun g => g.val x = u ∧ g.val y = v) ≤ (1+4/(n:ℝ))/(n:ℝ)^2

def pointTuple (x : Fin n) : Tuples n 1 :=
  ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩

lemma point_event (x y : Fin n) (g : A n) :
    g • pointTuple x = pointTuple y ↔ g.val x = y := by
  constructor
  · exact fun h => congrArg (fun u : Tuples n 1 => u 0) h
  intro h
  exact Function.Embedding.ext fun _ => h

theorem draw_of_level (hn : Tall n) (h : Level S r 2) :
    ∃ μ : Babai.Law (ball S r), Draw μ := by
  obtain ⟨room,μ,mix⟩ := h
  have np := hn.pos
  have n2 : (2:ℝ) ≤ n := by linarith only [hn.huge]
  have eps : precision n 2 ≤ 1/(n:ℝ) := by
    rw [precision,one_div]
    exact inv_anti₀ np (le_self_pow₀ hn.one.le (by decide))
  refine ⟨μ,hn,?_,?_⟩
  · intro x y
    have a := abs_le.mp (Babai.Law.mixes_iff.mp (marginal mix room (by decide : 1 ≤ 2))
      (pointTuple x) (pointTuple y))
    have same : (fun g : A n => if g • pointTuple x = pointTuple y then (1:ℝ) else 0) =
        fun g => bit (g.val x = y) := by
      funext g
      by_cases p : g.val x = y <;> simp [point_event,p]
    erw [same,tuple_card,Nat.descFactorial_one] at a
    unfold Babai.Law.prob
    simp only [div_eq_mul_inv,one_mul] at *
    have b := mul_le_mul_of_nonneg_right eps (inv_nonneg.mpr np.le)
    constructor <;> linarith only [a.1,a.2,b]
  intro x y hxy u v
  by_cases uv : u = v
  · subst v
    have zero : μ.prob (fun g => g.val x = u ∧ g.val y = u) = 0 := by
      rw [Babai.Law.prob,← μ.const 0]
      exact μ.congr fun g _ => bit_no fun p => hxy (g.val.injective (p.1.trans p.2.symm))
    rw [zero]
    positivity
  have a := (abs_le.mp (Babai.Law.mixes_iff.mp mix (pair x y hxy) (pair u v uv))).2
  have same : (fun g : A n => if g • pair x y hxy = pair u v uv then (1:ℝ) else 0) =
      fun g => bit (g.val x = u ∧ g.val y = v) := by
    funext g
    by_cases p : g.val x = u ∧ g.val y = v <;> simp only [pair_eq,bit] <;> simp [p]
  erw [same,tuple_card,Nat.descFactorial_succ,Nat.descFactorial_one,Nat.cast_mul,
    Nat.cast_sub (by have := hn.size; omega),Nat.cast_one] at a
  have hm : 0 < (n:ℝ)-1 := by linarith
  have c : 0 < ((n:ℝ)-1)*n := by positivity
  refine le_trans (b := (1+1/(n:ℝ))/(((n:ℝ)-1)*n)) ?_ ?_
  · unfold Babai.Law.prob
    rw [div_eq_mul_inv]
    linarith only [a,mul_le_mul_of_nonneg_right eps (inv_nonneg.mpr c.le)]
  field_simp
  linarith only [n2]

lemma cardBits {α : Type*} [Fintype α] (E : Finset α) :
    ∑ x, bit (x ∈ E) = (E.card:ℝ) := by
  rw [bit_sum]
  simp

lemma cardWithin {α : Type*} (D E : Finset α) [DecidableEq α] :
    ∑ x ∈ D, bit (x ∈ E) = ((D ∩ E).card:ℝ) := by
  rw [bit_sum]
  congr 2

lemma sum_real_upper {α : Type*} (E : Finset α) {f : α → ℝ}
    (h : ∀ x ∈ E, f x ≤ a) : ∑ x ∈ E, f x ≤ E.card*a := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

lemma sum_real_lower {α : Type*} (E : Finset α) {f : α → ℝ}
    (h : ∀ x ∈ E, a ≤ f x) : E.card*a ≤ ∑ x ∈ E, f x := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

namespace Draw
variable (h : Draw μ)
include h

lemma pick (x : Fin n) (f : Fin n → ℝ) (pos : ∀ u, 0 ≤ f u) :
    (1-1/(n:ℝ))/n * ∑ u, f u ≤ μ.mean (fun g => f (g.val x)) ∧
    μ.mean (fun g => f (g.val x)) ≤ (1+1/(n:ℝ))/n * ∑ u, f u := by
  have a : μ.mean (fun g => f (g.val x)) =
      ∑ u, f u * μ.prob (fun g => g.val x = u) := by
    simp only [Babai.Law.prob, ← μ.scale]
    rw [← μ.linear_sum _ (fun u g => f u * bit (g.val x = u))]
    apply μ.congr
    intro g _
    simp [bit]
  rw [a,mul_sum,mul_sum]
  constructor
  · exact sum_le_sum fun i _ => (mul_comm ..).le.trans
      (mul_le_mul_of_nonneg_left (h.one x i).1 (pos i))
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (h.one x i).2 (pos i)).trans_eq
    (mul_comm ..)

lemma twin (xy : x ≠ y) (f : Fin n → Fin n → ℝ) (pos : ∀ u v, 0 ≤ f u v) :
    μ.mean (fun g => f (g.val x) (g.val y)) ≤ (1+4/(n:ℝ))/(n:ℝ)^2 * ∑ u, ∑ v, f u v := by
  have a : μ.mean (fun g => f (g.val x) (g.val y)) =
      ∑ u, ∑ v, f u v * μ.prob (fun g => g.val x = u ∧ g.val y = v) := by
    have eq (g : A n) : f (g.val x) (g.val y) =
        ∑ u, ∑ v, f u v * bit (g.val x = u ∧ g.val y = v) := by
      rw [sum_eq_single (g.val x)]
      · simp [bit]
      · intro u _ ne
        exact (sum_eq_zero fun v _ => by rw [bit_no fun w => ne w.1.symm,mul_zero])
      · simp
    simp_rw [eq]
    rw [μ.linear_sum univ (fun u g => ∑ v, f u v * bit (g.val x = u ∧ g.val y = v))]
    apply sum_congr rfl
    intro u _
    rw [μ.linear_sum univ (fun v g => f u v * bit (g.val x = u ∧ g.val y = v))]
    simp only [μ.scale,Babai.Law.prob]
  rw [a,mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_sum]
  exact sum_le_sum fun v _ => (mul_le_mul_of_nonneg_left (h.two xy u v)
    (pos u v)).trans_eq (mul_comm ..)

end Draw

end Diameter250.Initial.Duo
