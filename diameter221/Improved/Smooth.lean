import Improved.Mode

/-!
# Smoothing with a bounded test

The starting point is the cube noise estimate in Reduction.Nested.
We pay the smaller mode penalty and use a test of magnitude one.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Cube Babai.Alt
namespace Diameter250.Slices
variable {α : Type*} [Fintype α] [DecidableEq α] {x y t : ℝ} {n k d a b : ℕ}
variable {f g : Finset α → ℝ}

def penalty (n a b d : ℕ) (t x : ℝ) :=
  (4*(b:ℝ))*((b:ℝ)+1) * (t * (((n:ℝ)+1)*(n:ℝ)^d) + (√((a:ℝ)/b))^d * x)

theorem slice_noise (ha : 0 < a) (hab : a < b) (hb : b < Fintype.card α)
    (hf : ∀ A, |f A| ≤ x) (hg : ∀ A, |g A| ≤ y) (ht : 0 ≤ t)
    (low : ∀ I : Finset α, I.card < d →
      |coeff ((a:ℝ)/Fintype.card α) (onSize a f) I *
        coeff ((b:ℝ)/Fintype.card α) (onSize b g) I| ≤ t) :
    |meanJoint a b f g| ≤ penalty (Fintype.card α) a b d t (x*y) := by
  obtain ⟨c,cs⟩ := corr_estimate ha hab hb
  have h := probability ha (hab.trans hb)
  have j := probability (ha.trans hab) hb
  have e := noise ((ha.trans hab).trans hb) h j (c.trans cs)
    (keep_bound a hf) (keep_bound b hg) ht low
  have pm := joint ha hab hb
  have bp := ha.trans hab
  have pp := nonneg_of_mul_nonneg_right (zero_le_one.trans pm) (by positivity)
  rw [← uncondition ha hab hb,abs_mul,abs_of_nonneg pp] at e
  apply (le_mul_of_one_le_left (abs_nonneg _) pm).trans
  rw [mul_assoc,penalty]
  refine mul_le_mul_of_nonneg_left (e.trans (add_le_add_right ?_ _)) (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.cpos j).le c _)
    (mul_nonneg ((abs_nonneg _).trans (hf ∅)) ((abs_nonneg _).trans (hg ∅)))

theorem down_average (ha : 0 < a) (hab : a < b) (hb : b < Fintype.card α)
    (hf : ∀ A, |f A| ≤ x) (ht : 0 ≤ t) (low : tiny b d t f) :
    Cube.avg (layer α a) (fun A => |Cube.avg (above b A) f|) ≤
      penalty (Fintype.card α) a b d t x := by
  let g (A : Finset α) := direction (Cube.avg (above b A) f)
  have hg (A : Finset α) : |g A| ≤ 1 := dir_le _
  have y (z : ℝ) : direction z * z = |z| := (mul_comm _ _).trans (satisfy _)
  have e : Cube.avg (layer α a) (fun A => |Cube.avg (above b A) f|) = meanJoint a b g f := by
    simpa only [meanJoint,g,y] using down hab.le g f
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [← one_mul x]
  apply slice_noise ha hab hb hg hf ht
  intro I hi
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (coeff_le (probability ha (hab.trans hb)) (keep_bound a hg) I)).trans (low I hi)

open Nest
variable {U : Finset (Fin n)} {F : Finset (Fin n) → Sym n → ℝ}
variable {B : Finset (A n)} {μ : Babai.Law B}

def cost (n k a b d : ℕ) := penalty n a b d (precision n k * (2*1)) (2*1)

theorem larger (r : Range n k a b d)
    (h : μ.Mixes (Tuples n k) (precision n k)) (hu : d ≤ k+1-U.card)
    (hf : ∀ D, Queries U (F D)) (size : ∀ D v, |F D v| ≤ 1) :
    Cube.avg (layer (Fin n) a) (fun T => |Cube.avg (above b T) (discrepancy μ F)|) ≤
      cost n k a b d := by
  have he : 0 ≤ precision n k := by unfold precision;positivity
  have low := low_queries h r.hk (r.pos.trans r.ab) r.bn he hu r.degree hf size
  have q := down_average r.pos r.ab (by rw [Fintype.card_fin];exact r.bn)
    (magnitude μ size) (by positivity) low
  rw [Fintype.card_fin] at q
  exact q

open Arrows
variable {i u : ℕ} {S : Finset (A n)} {r R : ℝ}
  {h : Finset (Fin n) → A n}

lemma ordinary (hr : 0 ≤ r) (hR : 0 ≤ R) (e : Fixers S R u h) (l : Level S r k)
    (a : Range n k i u d) (small : d ≤ k-1) :
    Ordinary S (R+2*r) i ((n:ℝ)^2*(4*n*cost n k i u d)) := by
  obtain ⟨_,μ,hμ⟩ := l
  have b := layer_ready (a.ab.trans a.bn).le
  let ν := Law.uniform b
  apply ordinary_of_missing (a.ab.trans a.bn).le
  intro x y
  have c := larger a hμ (U:={x,y}) (F:=test h x y)
    (by have := card_insert_le x {y};rw [card_singleton] at this;omega)
    test_queries (by intro D v; rw [test,abs_of_nonneg (bit_pos _)]; exact bit_le _)
  let f (P : Finset (Fin n)) := |Cube.avg (above u P) (discrepancy μ (test h x y))|
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c (by positivity))
  change ν.prob _ ≤ 4*n*ν.mean f
  rw [← ν.scale]
  apply ν.mono
  intro P hP
  by_cases m : Missing S (R+2*r) x y P
  · rw [bit_yes m]
    exact missing_cost hr hR e
      (above_ready ((layer_mem.mp hP).le.trans a.ab.le) a.bn.le) m
  rw [bit_no m]
  unfold f
  positivity

end Diameter250.Slices
