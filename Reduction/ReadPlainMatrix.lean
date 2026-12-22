import Reduction.ReadPlainQuery
import Reduction.ReadMatrix

/-! Lemma 4.2, lines 443–459. Each test selects one entry per
row of a common two-column array. The first permutation follows a law on
an arbitrary set of permutations. The other is uniform and independent. -/
noncomputable section
open Finset Classical
namespace Babai.Alt.Reading.Plain.Matrix
open Slot
open Babai.Alt.Reading.Matrix (Board Graph Lines arc_lines density
  density_arc density_flip different_views)

variable {n a k M : ℕ} [NeZero n] {B : Finset (Perms n)} {μ : Law B}
  {p d : ℝ} {x y : Fin n}

private lemma both (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> simp [h]

private lemma uniform_image (x : Fin n) (f : Fin n → ℝ) :
    (randomPerm n).mean (fun σ => f (σ x)) = (labels n).mean f := by
  rw [randomPerm_mean, flat_mean]
  exact unif_orbit (G:=Sym n) f x

private lemma one_relative (hk : 2 ≤ k) (room : k+2 ≤ n)
    (mix : μ.Mixes (Tuples n k) (precision n k)) (x : Fin n)
    (f : Fin n → ℝ) (hf : ∀ u, 0 ≤ f u) :
    |μ.mean (fun v => f (v x)) - (labels n).mean f| ≤ precision n k * (labels n).mean f := by
  have q : Queries {x} (fun σ => f (σ x)) := by
    intro σ τ eq
    exact congrArg f (eq x (by simp))
  have e := Plain.query_diff mix room (by simp; omega : ({x} : Finset _).card ≤ k)
    q (fun σ => hf _)
  rw [uniform_image] at e
  exact e

/-- Average over the second label off the first using the symmetry of
the uniform permutation. Only two distinct sources are needed. -/
private lemma uniform_two (hn : 100 ≤ n) (hp : 0 ≤ p)
    (hxy : x ≠ y) (P Q : Fin n → Prop)
    (l : (labels n).prob P ≤ 30*p) (r : (labels n).prob Q ≤ 30*p) :
    (randomPerm n).prob (fun σ => P (σ x) ∧ Q (σ y)) ≤ (60*p)*(30*p) := by
  let U := univ.filter Q
  let F : Sym n → ℝ := fun σ => bit (P (σ x))
  have q : Queries {x} F := by
    intro σ τ e
    unfold F
    rw [e x (by simp)]
  have card : (U.card:ℝ) ≤ 2*(15*p)*n := by
    rw [flat_count,Fintype.card_fin] at r
    have t := (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp r
    exact t.trans_eq (by ring)
  have h := Slot.Pair.extra (T:={x}) (z:=y) (Y₀:=fun _ => U) (p:=15*p)
    (by simp; omega) (by simpa using Ne.symm hxy) q (fun σ => bit_pos _)
    (fun _ _ _ => rfl) (fun _ => card)
  have e : (randomPerm n).mean F = (labels n).prob P :=
    uniform_image x (fun i => bit (P i))
  rw [e,show (4:ℝ)*(15*p)=60*p by ring] at h
  have c : ∀ i, i ∈ U ↔ Q i := by simp [U]
  simp only [F,c] at h
  simp only [Law.prob,both]
  exact h.trans (mul_le_mul_of_nonneg_left l (by positivity))

private lemma law_two (hn : 100 ≤ n) (hk : 2 ≤ k) (room : k+2 ≤ n)
    (mix : μ.Mixes (Tuples n k) (precision n k)) (hp : 0 ≤ p)
    (hxy : x ≠ y) (P Q : Fin n → Prop)
    (l : (labels n).prob P ≤ 30*p) (r : (labels n).prob Q ≤ 30*p) :
    μ.prob (fun v => P (v x) ∧ Q (v y)) ≤ (60*p)^2 := by
  let F : Sym n → ℝ := fun σ => bit (P (σ x) ∧ Q (σ y))
  have q : Queries {x,y} F := by
    intro σ τ e
    unfold F
    rw [e x (by simp), e y (by simp)]
  have size : ({x,y} : Finset _).card ≤ k :=
    (card_insert_le _ _).trans (by simp; omega)
  have u := (abs_le.mp (Plain.query_diff mix room size q (fun _ => bit_pos _))).2
  have m : (randomPerm n).mean F ≤ (60*p)*(30*p) := uniform_two hn hp hxy P Q l r
  have z : 0 ≤ (randomPerm n).mean F := (randomPerm n).lower F 0 (fun _ _ => bit_pos _)
  change μ.mean (fun v => F v) ≤ _
  linarith only [m,z,u,mul_le_mul_of_nonneg_right (precision_small hn (by omega : 1 ≤ k)) z]

variable {G H : Graph n a}

abbrev Outcome (n a : ℕ) := Board n a × (Perms n × Sym n)
abbrev draw (a : ℕ) (μ : Law B) :=
  (flat (Board n a)).independent (μ.independent (randomPerm n))

/-- The first variable is sampled by the given law. The other one is a
uniformly relabelled point. Transposing the graph reverses the roles. -/
def cell (H : Graph n a) (I : Pick a 2) (x y : Fin n) (w : Outcome n a) :=
  H (view I w.1) (w.2.1 x) (w.2.2 y)

/-- A minus hit at any specified place has the claimed relative error. -/
theorem cell_relative (hk : 2 ≤ k) (room : k+2 ≤ n)
    (mix : μ.Mixes (Tuples n k) (precision n k))
    (dens : density G = p) (I : Pick a 2) (x y : Fin n) :
    |(draw a μ).prob (cell G I x y) - p| ≤ precision n k * p := by
  let f (u z : Fin n) := (lists n a).prob (fun P => G P u z)
  have e (v : Perms n) (σ : Sym n) :
      (flat (Board n a)).prob (fun Q => cell G I x y (Q,v,σ)) = f (v x) (σ y) :=
    marginal_view I (fun P => bit (G P (v x) (σ y)))
  rw [Law.independent_swap,Law.independent_prob]
  change |μ.mean (fun v => (randomPerm n).mean fun σ =>
    (flat (Board n a)).prob (fun Q => cell G I x y (Q,v,σ))) - p| ≤ _
  simp_rw [e,uniform_image y]
  rw [← dens]
  exact one_relative hk room mix x (fun u => (labels n).mean (f u))
    (fun u => (labels n).lower _ _ fun z _ => (lists n a).prob_nonneg _)

lemma cell_lower_99 (hn : 100 ≤ n) (hk : 2 ≤ k) (room : k+2 ≤ n)
    (mix : μ.Mixes (Tuples n k) (precision n k))
    (dens : density G = p) (I : Pick a 2) (x y : Fin n) :
    99/100*p ≤ (draw a μ).prob (cell G I x y) := by
  have hp : 0 ≤ p := by
    rw [←dens]
    exact Law.lower _ _ _ fun _ _ => Law.lower _ _ _ fun _ _ => Law.prob_nonneg _ _
  linarith only [(abs_le.mp (cell_relative hk room mix dens I x y)).1,
    mul_le_mul_of_nonneg_right (precision_small hn (by omega : 1 ≤ k)) hp]

lemma cell_lower (hn : 100 ≤ n) (hk : 2 ≤ k) (room : k+2 ≤ n)
    (mix : μ.Mixes (Tuples n k) (precision n k))
    (dens : density G = p) (I : Pick a 2) (x y : Fin n) :
    9/10*p ≤ (draw a μ).prob (cell G I x y) := by
  linarith only [cell_lower_99 hn hk room mix dens I x y,
    (draw a μ).prob_nonneg (cell G I x y)]

private lemma single_grid (h : Lines H p) (ha : 0 < a)
    (I : Pick a 2) (x y : Fin n) :
    (flat (Board n a)).prob (fun Q => H (view I Q) x y) ≤ 30*p := by
  rw [Law.prob,marginal_view I (fun P => bit (H P x y)),← flat_fresh (⟨0,ha⟩ : Fin a)]
  exact Law.cap _ _ _ (fun P _ => h.slots _ P x y)

lemma cell_upper (μ : Law B) (h : Lines H p) (ha : 0 < a)
    (I : Pick a 2) (x y : Fin n) :
    (draw a μ).prob (cell H I x y) ≤ 30*p := by
  rw [Law.independent_swap,Law.independent_prob]
  exact Law.cap _ _ _ (fun w _ => single_grid h ha I (w.1 x) (w.2 y))

theorem cell_pair (hn : 100 ≤ n) (hk : 2 ≤ k) (room : k+2 ≤ n)
    (mix : μ.Mixes (Tuples n k) (precision n k)) (h : Lines H p)
    (I J : Pick a 2) (x y z t : Fin n)
    (ne : I ≠ J ∨ x ≠ z ∨ y ≠ t) :
    (draw a μ).prob (fun w => cell H I x y w ∧ cell H J z t w) ≤ (60*p)^2 := by
  rcases ne with diff|diff
  · rw [Law.independent_swap,Law.independent_prob]
    exact Law.cap _ _ _ (fun w _ =>
      different_views h diff (w.1 x) (w.2 y) (w.1 z) (w.2 t))
  rw [Law.independent_prob]
  apply Law.cap
  intro Q _
  rcases diff with dx|dy
  · rw [Law.independent_swap,Law.independent_prob]
    exact Law.cap _ _ _ fun σ _ =>
      law_two hn hk room mix h.pos dx
        (fun b => H (view I Q) b (σ y)) (fun b => H (view J Q) b (σ t))
        (h.rows _ _) (h.rows _ _)
  rw [Law.independent_prob]
  apply Law.cap
  intro v _
  exact (uniform_two hn h.pos dy
    (fun b => H (view I Q) (v x) b) (fun b => H (view J Q) (v z) b)
    (h.cols _ _) (h.cols _ _)).trans (by nlinarith only [sq_nonneg p])

abbrev wide (W : Finset (Fin n)) (θ : Fin M ↪ Pick a 2)
    (F : Graph n a) (j : Fin n) (i : ↥W × Fin M) :=
  cell F (θ i.2) i.1.val j

abbrev narrow (W : Finset (Fin n)) (θ : Fin M ↪ Pick a 2)
    (F : Graph n a) (j : ↥W) (i : Fin M) :=
  cell (Babai.Alt.Reading.Matrix.flip F) (θ i) j.val 0

section Branches
variable {G H : Rel n (a+2)}

/-- Use the rows of VW and all columns. -/
theorem wide_bounds (hn : 100 ≤ n) (hk : 2 ≤ k) (room : k+2 ≤ n)
    (ha : 0 < a) (mix : μ.Mixes (Tuples n k) (precision n k))
    (dens : (lists n (a+2)).prob G = d/n)
    (fib : ∀ i P, ((univ.filter fun z => H (Function.update P i z)).card:ℝ) ≤ 30*d)
    (W : Finset (Fin n)) (θ : Fin M ↪ Pick a 2) :
    (∀ j i, 9/10*(d/n) ≤ (draw a μ).prob (wide W θ (arc G) j i)) ∧
    (∀ j i, (draw a μ).prob (wide W θ (arc H) j i) ≤ 30*(d/n)) ∧
    (∀ u v : Fin n × (↥W × Fin M), u ≠ v →
      (draw a μ).prob (fun w => wide W θ (arc H) u.1 u.2 w ∧
        wide W θ (arc H) v.1 v.2 w) ≤ (60*(d/n))^2) := by
  have c := (arc_lines H (((lists n (a+2)).prob_nonneg G).trans_eq dens) fib)
  have b := ((density_arc G).trans dens)
  refine ⟨fun j i => cell_lower hn hk room mix b _ _ _,
    fun j i => cell_upper μ c ha _ _ _,?_⟩
  intro u v ne
  apply cell_pair hn hk room mix c
  by_contra! e
  exact ne (Prod.ext e.2.2 (Prod.ext (Subtype.ext e.2.1) (θ.injective e.1)))

/-- Use one uniform row and the columns of VW. -/
theorem narrow_bounds (hn : 100 ≤ n) (hk : 2 ≤ k) (room : k+2 ≤ n)
    (ha : 0 < a) (mix : μ.Mixes (Tuples n k) (precision n k))
    (dens : (lists n (a+2)).prob G = d/n)
    (fib : ∀ i P, ((univ.filter fun z => H (Function.update P i z)).card:ℝ) ≤ 30*d)
    (W : Finset (Fin n)) (θ : Fin M ↪ Pick a 2) :
    (∀ j i, 9/10*(d/n) ≤ (draw a μ).prob (narrow W θ (arc G) j i)) ∧
    (∀ j i, (draw a μ).prob (narrow W θ (arc H) j i) ≤ 30*(d/n)) ∧
    (∀ u v : ↥W × Fin M, u ≠ v →
      (draw a μ).prob (fun w => narrow W θ (arc H) u.1 u.2 w ∧
        narrow W θ (arc H) v.1 v.2 w) ≤ (60*(d/n))^2) := by
  have c := (arc_lines H (((lists n (a+2)).prob_nonneg G).trans_eq dens) fib).flip
  have b := (density_flip (arc G)).trans ((density_arc G).trans dens)
  refine ⟨fun j i => cell_lower hn hk room mix b _ _ _,
    fun j i => cell_upper μ c ha _ _ _,?_⟩
  intro u v ne
  apply cell_pair hn hk room mix c
  by_contra! e
  exact ne (Prod.ext (Subtype.ext e.2.1) (θ.injective e.1))

end Branches

#print axioms wide_bounds
#print axioms narrow_bounds
end Babai.Alt.Reading.Plain.Matrix

