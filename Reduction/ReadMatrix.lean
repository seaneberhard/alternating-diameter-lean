import Reduction.Statistics

/-! Lemma 4.2, lines 443–459.  Use both columns of a random array.  For tests
with different selections we have two independent letters in a row where
they differ.  For a common selection we use two images of one permutation.
The actual experiments at the end are indexed as in ReadClosure. -/
noncomputable section
open Finset Classical
namespace Babai.Alt.Reading.Matrix
open Slot
variable {n a k M : ℕ} [NeZero n] {B : Finset (A n)} {μ : Law B}
  {p d : ℝ} {x y : Fin n}

private lemma both (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> simp [h]

private lemma uniform_image (x : Fin n) (f : Fin n → ℝ) :
    (randomPerm n).mean (fun σ => f (σ x)) = (labels n).mean f := by
  rw [randomPerm_mean, flat_mean]
  exact unif_orbit (G:=Sym n) f x

private lemma one_lower (hn : 100 ≤ n) (hk : 2 ≤ k) (room : k+2 ≤ n)
    (mix : μ.Mixes (Tuples n k) (precision n k)) (x : Fin n)
    (f : Fin n → ℝ) (hf : ∀ u, 0 ≤ f u) :
    9/10 * (labels n).mean f ≤ μ.mean (fun v => f (v.val x)) := by
  have q : Queries {x} (fun σ => f (σ x)) := by
    intro σ τ eq
    exact congrArg f (eq x (by simp))
  have e := (abs_le.mp (query_diff mix room (by simp; omega : ({x} : Finset _).card ≤ k)
    q (fun σ => hf _))).1
  rw [uniform_image] at e
  have h := (labels n).lower f 0 (fun u _ => hf u)
  linarith only [e,h,mul_le_mul_of_nonneg_right (precision_small hn (by omega : 1 ≤ k)) h]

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
  have h := Pair.extra (T:={x}) (z:=y) (Y₀:=fun _ => U) (p:=15*p)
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
    μ.prob (fun v => P (v.val x) ∧ Q (v.val y)) ≤ (60*p)^2 := by
  let F : Sym n → ℝ := fun σ => bit (P (σ x) ∧ Q (σ y))
  have q : Queries {x,y} F := by
    intro σ τ e
    unfold F
    rw [e x (by simp), e y (by simp)]
  have size : ({x,y} : Finset _).card ≤ k :=
    (card_insert_le _ _).trans (by simp; omega)
  have u := (abs_le.mp (query_diff mix room size q (fun _ => bit_pos _))).2
  have m : (randomPerm n).mean F ≤ (60*p)*(30*p) := uniform_two hn hp hxy P Q l r
  have z : 0 ≤ (randomPerm n).mean F := (randomPerm n).lower F 0 (fun _ _ => bit_pos _)
  change μ.mean (fun v => F v.val) ≤ _
  linarith only [m,z,u,mul_le_mul_of_nonneg_right (precision_small hn (by omega : 1 ≤ k)) z]

abbrev Graph (n a : ℕ) := Listing n a → Fin n → Fin n → Prop
def flip (G : Graph n a) : Graph n a := fun P x y => G P y x

/-- p is d/n. These are one-coordinate bounds, with all other inputs
fixed. No concentration or approximate regularity is assumed. -/
structure Lines (H : Graph n a) (p : ℝ) : Prop where
  pos : 0 ≤ p
  slots : ∀ (i : Fin a) P x y,
    (labels n).prob (fun z => H (Function.update P i z) x y) ≤ 30*p
  rows : ∀ P y, (labels n).prob (fun z => H P z y) ≤ 30*p
  cols : ∀ P x, (labels n).prob (fun z => H P x z) ≤ 30*p

variable {G H : Graph n a}

lemma Lines.flip (h : Lines H p) : Lines (Matrix.flip H) p :=
  ⟨h.pos,fun i P x y => h.slots i P y x,h.cols,h.rows⟩

def density (G : Graph n a) :=
  (labels n).mean fun x => (labels n).mean fun y =>
    (lists n a).prob (fun P => G P x y)

lemma density_flip (G : Graph n a) : density (flip G) = density G :=
  Law.swap _ _ (fun x y => (lists n a).prob (fun P => G P y x))

lemma density_arc (R : Rel n (a+2)) :
    density (arc R) = (lists n (a+2)).prob R := by
  rw [← density_flip, Law.prob, flat_put]
  simp_rw [flat_put (a:=a)]
  rfl

lemma arc_lines (R : Rel n (a+2)) (hd : 0 ≤ d/n)
    (fib : ∀ i P, ((univ.filter fun z => R (Function.update P i z)).card:ℝ) ≤ 30*d) :
    Lines (arc R) (d/n) := by
  have h (i : Fin (a+2)) (P : Listing n (a+2)) :
      (labels n).prob (fun z => R (Function.update P i z)) ≤ 30*(d/n) := by
    rw [flat_count,Fintype.card_fin,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (fib i P) (by positivity)
  refine ⟨hd,?_,?_,?_⟩
  · intro i P x y
    simpa only [arc,put,← Fin.cons_update] using h i.succ.succ (put y (put x P))
  · intro P y
    simpa only [arc,put,← Fin.cons_update,Fin.update_cons_zero] using
      h (Fin.succ 0) (put y (put y P))
  · intro P x
    simpa only [arc,put,Fin.update_cons_zero] using h 0 (put x (put x P))

abbrev Board (n a : ℕ) := Slot.Grid (Fin n) a 2
abbrev Outcome (n a : ℕ) := Board n a × (A n × Sym n)
abbrev draw (a : ℕ) (μ : Law B) :=
  (flat (Board n a)).independent (μ.independent (randomPerm n))

/-- The first variable is sampled by the given law. The other one is a
uniformly relabelled point. Transposing the graph reverses the roles. -/
def cell (H : Graph n a) (I : Pick a 2) (x y : Fin n) (w : Outcome n a) :=
  H (view I w.1) (w.2.1.val x) (w.2.2 y)

lemma cell_lower (hn : 100 ≤ n) (hk : 2 ≤ k) (room : k+2 ≤ n)
    (mix : μ.Mixes (Tuples n k) (precision n k))
    (dens : density G = p) (I : Pick a 2) (x y : Fin n) :
    9/10*p ≤ (draw a μ).prob (cell G I x y) := by
  let f (u z : Fin n) := (lists n a).prob (fun P => G P u z)
  have e (v : A n) (σ : Sym n) :
      (flat (Board n a)).prob (fun Q => cell G I x y (Q,v,σ)) = f (v.val x) (σ y) :=
    marginal_view I (fun P => bit (G P (v.val x) (σ y)))
  rw [Law.independent_swap, Law.independent_prob]
  change 9/10*p ≤ μ.mean (fun v => (randomPerm n).mean fun σ =>
    (flat (Board n a)).prob (fun Q => cell G I x y (Q,v,σ)))
  simp_rw [e,uniform_image y]
  rw [← dens]
  exact one_lower hn hk room mix x (fun u => (labels n).mean (f u))
    (fun u => (labels n).lower _ _ fun z _ => (lists n a).prob_nonneg _)

private lemma line_average (h : Lines H p) (i : Fin a) (x y : Fin n)
    (U : Finset (Fin a)) (hi : i ∉ U) (P : Listing n a) :
    (lists n a).prob (fun R => H (splice U P R) x y) ≤ 30*p := by
  rw [Law.prob, ← flat_fresh i]
  apply Law.cap
  intro R _
  have e (z : Fin n) :
      splice U P (Function.update R i z) = Function.update (splice U P R) i z := by
    funext j
    by_cases hj : j = i
    · subst j; simp [splice,hi]
    simp [splice,hj]
  simp_rw [e]
  exact h.slots i _ x y

private lemma single_grid (h : Lines H p) (ha : 0 < a)
    (I : Pick a 2) (x y : Fin n) :
    (flat (Board n a)).prob (fun Q => H (view I Q) x y) ≤ 30*p := by
  rw [Law.prob,marginal_view I (fun P => bit (H P x y)),← flat_fresh (⟨0,ha⟩ : Fin a)]
  exact Law.cap _ _ _ (fun P _ => h.slots _ P x y)

/-- If the choices differ, one row of the array supplies two separate
letters. The common entries in other rows are left completely fixed. -/
theorem different_views (h : Lines H p) {I J : Pick a 2} (ne : I ≠ J)
    (x y z t : Fin n) :
    (flat (Board n a)).prob (fun Q => H (view I Q) x y ∧ H (view J Q) z t) ≤
      (60*p)^2 := by
  obtain ⟨i,hi⟩ := not_forall.mp (fun e : ∀ i, I i = J i => ne (funext e))
  have ns : i ∉ shared I J := by simp [shared,hi]
  have hp := h.pos
  simp only [Law.prob,both]
  rw [joint_view I J (fun P => bit (H P x y)) (fun P => bit (H P z t))]
  have b := single_grid h (by have := i.isLt; omega) I x y
  calc
    _ ≤ (flat (Board n a)).mean (fun Q => 30*p*bit (H (view I Q) x y)) := by
      apply Law.mono
      intro Q _
      rw [mul_comm _ (bit _)]
      exact mul_le_mul_of_nonneg_left (line_average h i z t _ ns _) (bit_pos _)
    _ ≤ _ := by
      rw [Law.scale]
      exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 30*p)).trans
        (by nlinarith only [sq_nonneg p])

lemma cell_upper (μ : Law B) (h : Lines H p) (ha : 0 < a)
    (I : Pick a 2) (x y : Fin n) :
    (draw a μ).prob (cell H I x y) ≤ 30*p := by
  rw [Law.independent_swap,Law.independent_prob]
  exact Law.cap _ _ _ (fun w _ => single_grid h ha I (w.1.val x) (w.2 y))

theorem cell_pair (hn : 100 ≤ n) (hk : 2 ≤ k) (room : k+2 ≤ n)
    (mix : μ.Mixes (Tuples n k) (precision n k)) (h : Lines H p)
    (I J : Pick a 2) (x y z t : Fin n)
    (ne : I ≠ J ∨ x ≠ z ∨ y ≠ t) :
    (draw a μ).prob (fun w => cell H I x y w ∧ cell H J z t w) ≤ (60*p)^2 := by
  rcases ne with diff|diff
  · rw [Law.independent_swap,Law.independent_prob]
    exact Law.cap _ _ _ (fun w _ =>
      different_views h diff (w.1.val x) (w.2 y) (w.1.val z) (w.2 t))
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
    (fun b => H (view I Q) (v.val x) b) (fun b => H (view J Q) (v.val z) b)
    (h.cols _ _) (h.cols _ _)).trans (by nlinarith only [sq_nonneg p])

abbrev wide (W : Finset (Fin n)) (θ : Fin M ↪ Pick a 2)
    (F : Graph n a) (j : Fin n) (i : ↥W × Fin M) :=
  cell F (θ i.2) i.1.val j

abbrev narrow (W : Finset (Fin n)) (θ : Fin M ↪ Pick a 2)
    (F : Graph n a) (j : ↥W) (i : Fin M) :=
  cell (flip F) (θ i) j.val 0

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
end Babai.Alt.Reading.Matrix

