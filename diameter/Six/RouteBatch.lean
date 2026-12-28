import Six.RouteLeaf
import Six.NestLoss

/-! Clean groups of independent walks in paper.tex, lines 1894–1914 and
2382–2398. The same samples act on both letters throughout a group. -/

noncomputable section
namespace Six.RouteBatch
open Finset Babai.Alt RouteLeaf
open NestLoss (Pair actPair)

variable {I : Type} [Fintype I] {n b : ℕ}

private lemma sum_head (f : (Fin (b+1) → I) → ℝ) :
    ∑ j, f j = ∑ i : I, ∑ j : Fin b → I, f (Fin.cons i j) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (b+1) => I)), Fintype.sum_prod_type]
  rfl

/-- The first draw acts first. Each later success flag is tested at the
current position of the letter. -/
def prepend (v : Walk I n) (u : Walk (Fin b → I) n) : Walk (Fin (b+1) → I) n where
  p := {
    mass := fun j => v.p.mass (j 0) * u.p.mass (Fin.tail j)
    nn := fun j => mul_nonneg (v.p.nn _) (u.p.nn _)
    total := by
      rw [sum_head]
      simp only [Fin.cons_zero, Fin.tail_cons, ← mul_sum, u.p.total, mul_one, v.p.total] }
  w j := u.w (Fin.tail j) * v.w (j 0)
  ok x j := v.ok x (j 0) && u.ok ((v.w (j 0)).val x) (Fin.tail j)

/-- A sample is the full list of independent choices, including discarded steps. -/
def batch (v : Walk I n) : (b : ℕ) → Walk (Fin b → I) n
  | 0 => ⟨⟨fun _ => 1, fun _ => zero_le_one, by simp⟩, fun _ => 1, fun _ _ => true⟩
  | b+1 => prepend v (batch v b)

private theorem collect {X : Type} [Fintype X] [DecidableEq X]
    (p : I → ℝ) (ok : I → Prop) [DecidablePred ok] (jump : I → X) (f : X → ℝ) :
    (∑ i, if ok i then p i * f (jump i) else 0) =
    ∑ y, (∑ i, if ok i ∧ jump i = y then p i else 0) * f y := by
  simp only [sum_mul]
  rw [sum_comm (s := univ) (t := univ) (f := fun y i =>
    (if ok i ∧ jump i = y then p i else 0) * f y)]
  apply sum_congr rfl
  intro i _
  by_cases hi : ok i <;> simp [hi, ite_mul]

theorem row_prepend (v : Walk I n) (u : Walk (Fin b → I) n) (x t : Fin n) :
    (prepend v u).row x t = ∑ y, v.row x y * u.row y t := by
  refine Eq.trans ?_ (collect v.p.mass (fun i => v.ok x i = true)
      (fun i => (v.w i).val x) (fun y => u.row y t))
  unfold Walk.row Walk.slice
  rw [sum_head]
  refine sum_congr rfl fun i _ => ?_
  simp only [prepend, Fin.cons_zero, Fin.tail_cons, Bool.and_eq_true, Subgroup.coe_mul,
    Equiv.Perm.mul_apply, mul_sum, mul_ite, mul_zero]
  cases v.ok x i <;> simp

theorem row (v : Walk I n) (b : ℕ) (x t : Fin n) :
    (batch v b).row x t = ((Matrix.of v.row)^b) x t := by
  induction b generalizing x with
  | zero => simp [batch, Walk.row, Walk.slice, Matrix.one_apply]
  | succ b ih =>
    rw [batch, row_prepend, pow_succ', Matrix.mul_apply]
    simp only [ih, Matrix.of_apply]

private def pass (v : Walk I n) (x : Pair (Fin n)) (i : I) :=
  v.ok x.val.1 i && v.ok x.val.2 i

private theorem joint_eq (v : Walk I n) (x t : Pair (Fin n)) :
    v.joint x.val.1 x.val.2 t.val.1 t.val.2 =
      ∑ i, if pass v x i ∧ actPair (v.w i).val x = t then v.p.mass i else 0 := by
  unfold Walk.joint Walk.slice
  refine sum_congr rfl fun i _ => ?_
  have e : actPair (v.w i).val x = t ↔
      (v.w i).val x.val.1 = t.val.1 ∧ (v.w i).val x.val.2 = t.val.2 := by
    rw [Subtype.ext_iff, Prod.ext_iff]
    rfl
  by_cases h : v.ok x.val.2 i ∧ (v.w i).val x.val.2 = t.val.2
  · simp [pass, e, h]
  · rw [ite_eq_right h, ite_eq_right]
    exact fun hh => h ⟨(Bool.and_eq_true _ _ |>.mp hh.1).2, (e.mp hh.2).2⟩

theorem pair_prepend (v : Walk I n) (u : Walk (Fin b → I) n) (x t : Pair (Fin n)) :
    (prepend v u).joint x.val.1 x.val.2 t.val.1 t.val.2 =
      ∑ y : Pair (Fin n), v.joint x.val.1 x.val.2 y.val.1 y.val.2 *
        u.joint y.val.1 y.val.2 t.val.1 t.val.2 := by
  simp only [joint_eq]
  rw [sum_head]
  refine Eq.trans ?_ (collect v.p.mass (fun i => pass v x i = true)
    (fun i => actPair (v.w i).val x) (fun y =>
      ∑ j, if pass u y j ∧ actPair (u.w j).val y = t then u.p.mass j else 0))
  refine sum_congr rfl fun i _ => ?_
  have comp (j : Fin b → I) :
      actPair ((prepend v u).w (Fin.cons i j)).val x =
      actPair (u.w j).val (actPair (v.w i).val x) := by
    simp only [prepend, Fin.cons_zero, Fin.tail_cons]
    rfl
  have flags (j : Fin b → I) :
      pass (prepend v u) x (Fin.cons i j) =
      (pass v x i && pass u (actPair (v.w i).val x) j) := by
    simp only [pass, prepend, Fin.cons_zero, Fin.tail_cons, actPair]
    ac_rfl
  simp only [flags, comp, mul_sum, mul_ite, mul_zero]
  cases pass v x i <;> simp [prepend]

theorem pair (v : Walk I n) (b : ℕ) (x t : Pair (Fin n)) :
    (batch v b).joint x.val.1 x.val.2 t.val.1 t.val.2 =
      ((Matrix.of (fun x t : Pair (Fin n) =>
        v.joint x.val.1 x.val.2 t.val.1 t.val.2)) ^ b) x t := by
  induction b generalizing x with
  | zero =>
    have he : actPair (1 : Equiv.Perm (Fin n)) x = x := rfl
    simp [joint_eq, batch, pass, he, Matrix.one_apply]
  | succ b ih =>
    rw [batch, pair_prepend, pow_succ', Matrix.mul_apply]
    simp only [ih, Matrix.of_apply]

private theorem bad_prepend (v : Walk I n) (u : Walk (Fin b → I) n) (x : Fin n) :
    (prepend v u).failure x ≤ v.failure x + ∑ i, v.p.mass i * u.failure ((v.w i).val x) := by
  unfold Walk.failure
  rw [sum_head, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  cases h : v.ok x i with
  | false =>
    simp only [prepend, Fin.cons_zero, Fin.tail_cons, h, Bool.false_and, Bool.false_eq_true,
      ite_false, ← mul_sum, u.p.total, mul_one]
    apply le_add_of_nonneg_right
    exact mul_nonneg (v.p.nn _) (sum_nonneg fun j _ => by split; exact le_rfl; exact u.p.nn _)
  | true => simp [prepend, h, mul_sum, mul_ite]

/-- Summing over starting letters removes the change of position after the
first sample, since its action is a permutation. -/
theorem bad (v : Walk I n) (b : ℕ) :
    ∑ x, (batch v b).failure x ≤ (b:ℝ) * ∑ x, v.failure x := by
  induction b with
  | zero => simp [batch, Walk.failure]
  | succ b ih =>
    rw [batch]
    refine (sum_le_sum fun x _ => bad_prepend v (batch v b) x).trans ?_
    rw [sum_add_distrib, sum_comm (s := univ) (t := univ)
      (f := fun x i => v.p.mass i * (batch v b).failure ((v.w i).val x))]
    simp only [← mul_sum, Equiv.sum_comp, ← sum_mul, v.p.total, one_mul, Nat.cast_succ]
    linarith only [ih]

theorem short (v : Walk I n) (b : ℕ) (Λ : A n → ℝ) (unit : Λ 1 = 0)
    (sub : ∀ g h, Λ (g*h) ≤ Λ g + Λ h) (C : ℝ) (h : ∀ j, Λ (v.w j) ≤ C)
    (j : Fin b → I) : Λ ((batch v b).w j) ≤ (b:ℝ) * C := by
  induction b with
  | zero => simp [batch, unit]
  | succ b ih =>
    rw [batch, Nat.cast_succ, add_mul, one_mul]
    exact (sub _ _).trans (add_le_add (ih (Fin.tail j)) (h (j 0)))

theorem fixed (v : Walk I n) (b : ℕ) (x : Fin n) (h : ∀ j, (v.w j).val x = x)
    (j : Fin b → I) : ((batch v b).w j).val x = x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change ((batch v b).w (Fin.tail j)).val ((v.w (j 0)).val x) = x
    rw [h, ih]

end Six.RouteBatch
