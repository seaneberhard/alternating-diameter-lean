import Improved.Truncate
import Reduction.Covariance

/-!
# A unit bound for the gain

Success may vary with the group element. We are free to discard
negative gains before applying a lower bound on success. The covariance
budget here is absolute on the unit ball.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

variable {B C : Finset (A n)} {μ : Law B} {hB : B.Nonempty}
  {a b c H l s prob : ℝ} {event : A n → A n → Prop}


def Saving (μ : Law B) (hB : B.Nonempty) (P : Tuples n p) (u : Tuples n q → ℝ)
    (c : ℝ) := ∀ t : A n → Tuples n p → Tuples n q → ℝ, (μ.mean fun v =>
  (Law.uniform hB).mean fun x => gain (shifted u v x) (t v (observing P v x))) ≤ c

lemma from_record (r : Predicts μ P event prob a s l H)
    (hp : 0 < prob) (hb : 0 ≤ b) (hl : 0 ≤ l) (hh : 0 ≤ H)
    (price : s*a + l*b ≤ prob*c) (sa : 0 ≤ s*a) (hc : 0 ≤ c)
    (hu : energy u ≤ 1)
    (cov : ∀ V ∈ B, ∀ T ⊆ B, H ≤ (T.card:ℝ) → Cost μ (event V) T (shifted u) b) :
    Saving μ hB P u c := by
  intro t
  let ν := Law.uniform hB
  let g (v x : A n) := gain (shifted u v x) (t v (observing P v x))
  rcases (energy_nonneg u).eq_or_lt with z|pos
  · refine μ.cap _ _ fun v _ => ν.cap _ _ fun x _ => (gain_le _ _).trans ?_
    exact (energy_action u (v*x)).le.trans (z.ge.trans hc)
  let t' (v : A n) (R : Tuples n p) : Tuples n q → ℝ :=
    if 0 ≤ ν.mean (g v) then t v R else 0
  let f (v : A n) := ν.mean fun x => gain (shifted u v x) (t' v (observing P v x))
  have high (v) : max (ν.mean (g v)) 0 ≤ f v := by
    by_cases d : 0 ≤ ν.mean (g v)
    · rw [max_eq_left d]
      simp only [f,t',d,ite_true];exact le_rfl
    · rw [max_eq_right (le_of_not_ge d)]
      simp only [f,t',d,ite_false,gain_zero,ν.const,le_refl]
  have newprice : s*a + l*(b/energy u) ≤ prob*(c/energy u) := by
    rw [←mul_div_assoc,←mul_div_assoc,le_div_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
    exact (add_le_add (mul_le_of_le_one_right sa hu) le_rfl).trans price
  have bound := r.gain_bound hB hp (div_nonneg hb pos.le) hl hh newprice u
    (fun V hv T ht big => by rw [div_mul_cancel₀ _ pos.ne'];exact cov _ hv _ ht big)
    t' (fun v _ => (le_max_right _ _).trans (high v))
  rw [div_mul_cancel₀ _ pos.ne'] at bound
  exact (μ.mono (fun v _ => (le_max_left _ _).trans (high v))).trans bound

lemma Saving.add (d : Saving μ hB P u a) (e : Saving μ hB P w b) :
    Saving μ hB P (u+w) (2*(a+b)) := by
  intro t
  let t' (v : A n) (R : Tuples n p) (y : Tuples n q) := t v R y / 2
  let f (z : Tuples n q → ℝ) (v x : A n) :=
    gain (shifted z v x) (t' v (observing P v x))
  have eq (v x) : gain (shifted (u+w) v x) (t v (observing P v x)) =
      2 * (f u v x + f w v x) := by
    simp only [f,t',gain,energy,pairing,shifted,Pi.add_apply,mul_sum,←sum_add_distrib,
      ←sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [eq,Law.scale,Law.mean_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (d t') (e t')) (by norm_num)

lemma Saving.scale (d : Saving μ hB P u a) (c : ℝ) :
    Saving μ hB P (fun y => c*u y) (c^2*a) := by
  intro t
  by_cases h : c = 0
  · refine μ.cap _ _ fun v _ => (Law.uniform hB).cap _ _ fun x _ => (gain_le _ _).trans ?_
    simp [h,shifted,energy]
  let t' (v : A n) (R : Tuples n p) (y : Tuples n q) := t v R y / c
  have eq (v x : A n) : gain (shifted (fun y => c*u y) v x) (t v (observing P v x)) =
      c^2 * gain (shifted u v x) (t' v (observing P v x)) := by
    simp only [t',gain,energy,pairing,shifted,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    field_simp
  simp_rw [eq,Law.scale]
  exact mul_le_mul_of_nonneg_left (d t') (sq_nonneg _)

end Diameter250.Split
