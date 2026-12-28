import Six.RouteLayer

/-!
# Allowing one failed group

Paper.tex 1894–1914. For the two-point kernel, the two successful
trajectories must have a clean group in common. For a single trajectory
we count the paths whose last group is clean, controlling the exceptional
mass by the clean first group and the total discarded mass of the last.
-/
noncomputable section
namespace Six.RouteTriple
open Real Finset Babai.Alt RouteLate RouteRec RouteLeaf
open scoped Classical
variable {n k i : ℕ} {I : Type} [Fintype I] {p : RouteRec.Law I}
    {v : Walk I n} {x a t r : Fin n} {B : ℝ}

def majority (a b c : Bool) := (a && b) || (a && c) || (b && c)

lemma common_bit (a b c d e f : Bool) (h : majority a b c) (h' : majority d e f) :
    (a ∧ d) ∨ (b ∧ e) ∨ (c ∧ f) := by
  simp [majority] at h h'
  tauto

def three (v : Walk I n) : Walk (I × I × I) n where
  p := v.p.joint fun _ => v.p.joint fun _ => v.p
  w j := v.w j.2.2 * v.w j.2.1 * v.w j.1
  ok x j := majority (v.ok x j.1) (v.ok ((v.w j.1).val x) j.2.1)
    (v.ok ((v.w j.2.1).val ((v.w j.1).val x)) j.2.2)

def test (v : Walk I n) (x a t r : Fin n) (j : I) :=
  if v.ok x j ∧ (v.w j).val x = t ∧ v.ok a j ∧ (v.w j).val a = r then (1:ℝ) else 0

lemma mean_test (v : Walk I n) (x a t r : Fin n) :
    v.p.mean (test v x a t r) = v.joint x a t r := by
  unfold RouteLaw.Law.mean Walk.joint
  apply sum_congr rfl
  intro j _
  simp only [test,Walk.slice]
  split_ifs <;> simp_all

lemma mean_swap (p : RouteRec.Law I) (f : I → I → ℝ) :
    p.mean (fun j => p.mean (f j)) = p.mean (fun b => p.mean (fun j => f j b)) := by
  simp only [RouteLaw.Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma max_mean {f : I → ℝ} (h : ∀ j, f j ≤ B) : p.mean f ≤ B :=
  (p.mono (g := fun _ => B) h).trans_eq (p.const _)

lemma last_bound {f : I × I × I → ℝ}
    (h : ∀ j b, v.p.mean (fun l => f (j,b,l)) ≤ B) :
    (three v).p.mean f ≤ B := by
  simp only [three,RouteLaw.Law.tower]
  exact max_mean fun j => max_mean (h j)

lemma middle_bound {f : I × I × I → ℝ}
    (h : ∀ j l, v.p.mean (fun b => f (j,b,l)) ≤ B) :
    (three v).p.mean f ≤ B := by
  simp only [three,RouteLaw.Law.tower]
  refine max_mean fun j => ?_
  rw [mean_swap]
  exact max_mean (h j)

lemma first_bound {f : I × I × I → ℝ}
    (h : ∀ b l, v.p.mean (fun j => f (j,b,l)) ≤ B) :
    (three v).p.mean f ≤ B := by
  simp only [three,RouteLaw.Law.tower]
  rw [mean_swap]
  refine max_mean fun b => ?_
  rw [mean_swap]
  exact max_mean (h b)

structure Caps (v : Walk I n) : Prop where
  single : ∀ x t, v.row x t ≤ 1.0001/(n:ℝ)
  pair : ∀ x a, a ≠ x → ∀ t r, v.joint x a t r ≤ 1.1/(n:ℝ)^2
  missing : ∑ x, v.failure x ≤ 0.0001*(n:ℝ)

lemma test_le (v : Walk I n) (x a t r : Fin n) (j b l : I) :
    test (three v) x a t r (j,b,l) ≤
      test v x a ((v.w b).val.symm ((v.w l).val.symm t))
        ((v.w b).val.symm ((v.w l).val.symm r)) j +
      test v ((v.w j).val x) ((v.w j).val a) ((v.w l).val.symm t)
        ((v.w l).val.symm r) b +
      test v ((v.w b).val ((v.w j).val x)) ((v.w b).val ((v.w j).val a)) t r l := by
  unfold test
  split
  · rename_i h
    rcases h with ⟨hx,ht,ha,hr⟩
    change (v.w l).val ((v.w b).val ((v.w j).val x)) = t at ht
    change (v.w l).val ((v.w b).val ((v.w j).val a)) = r at hr
    simp only [Equiv.eq_symm_apply,ht,hr,and_true,true_and]
    rcases common_bit _ _ _ _ _ _ hx ha with h|h|h
    all_goals
      dsimp only [three] at h
      simp only [h.1,h.2,and_true,ite_true]
      split_ifs <;> norm_num
  · split_ifs <;> norm_num

lemma two (h : Caps v) (x a : Fin n) (ha : a ≠ x) (t r : Fin n) :
    (three v).joint x a t r ≤ 3.5/(n:ℝ)^2 := by
  let A : I × I × I → ℝ := fun j => test v x a
    ((v.w j.2.1).val.symm ((v.w j.2.2).val.symm t))
    ((v.w j.2.1).val.symm ((v.w j.2.2).val.symm r)) j.1
  let B : I × I × I → ℝ := fun j => test v ((v.w j.1).val x) ((v.w j.1).val a)
    ((v.w j.2.2).val.symm t) ((v.w j.2.2).val.symm r) j.2.1
  let C : I × I × I → ℝ := fun j => test v ((v.w j.2.1).val ((v.w j.1).val x))
    ((v.w j.2.1).val ((v.w j.1).val a)) t r j.2.2
  have hA : (three v).p.mean A ≤ 1.1/(n:ℝ)^2 :=
    first_bound fun b l => (mean_test v x a ((v.w b).val.symm ((v.w l).val.symm t))
      ((v.w b).val.symm ((v.w l).val.symm r))).trans_le (h.pair _ _ ha _ _)
  have hB : (three v).p.mean B ≤ 1.1/(n:ℝ)^2 :=
    middle_bound fun j l => (mean_test v _ _ ((v.w l).val.symm t) ((v.w l).val.symm r)).trans_le
      (h.pair _ _ ((v.w j).val.injective.ne ha) _ _)
  have hC : (three v).p.mean C ≤ 1.1/(n:ℝ)^2 :=
    last_bound fun j b => (mean_test v _ _ t r).trans_le
      (h.pair _ _ ((v.w b).val.injective.ne ((v.w j).val.injective.ne ha)) _ _)
  rw [← mean_test]
  apply le_trans ((three v).p.mono (g := fun j => A j + B j + C j)
    (fun j => test_le v x a t r j.1 j.2.1 j.2.2))
  rw [RouteLaw.Law.add,RouteLaw.Law.add]
  apply (add_le_add (add_le_add hA hB) hC).trans
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

def endClean (v : Walk I n) (x : Fin n) (j : I × I × I) :=
  v.ok ((v.w j.2.1).val ((v.w j.1).val x)) j.2.2

def lastOK (v : Walk I n) (x t : Fin n) (j : I × I × I) :=
  if endClean v x j ∧ (three v).ok x j ∧ ((three v).w j).val x = t then (1:ℝ) else 0

def lost (v : Walk I n) (x : Fin n) (j : I × I × I) :=
  if v.ok x j.1 ∧ ¬ endClean v x j then (1:ℝ) else 0

lemma lost_bound (hn : 0 < (n:ℝ)) (h : Caps v) (x : Fin n) :
    (three v).p.mean (lost v x) ≤ 0.0002 := by
  simp only [three,RouteLaw.Law.tower]
  rw [mean_swap]
  refine max_mean fun b => ?_
  have hit (j : I) :
      v.p.mean (fun l => lost v x (j,b,l)) =
      if v.ok x j then v.failure ((v.w b).val ((v.w j).val x)) else 0 := by
    simp only [lost,endClean,RouteLaw.Law.mean,Walk.failure]
    by_cases hx : v.ok x j <;> simp [hx]
    exact sum_congr rfl fun l _ => by cases v.ok ((v.w b).val ((v.w j).val x)) l <;> simp
  simp_rw [hit]
  calc
    _ = ∑ t, v.row x t * v.failure ((v.w b).val t) := by
      simp only [Walk.row,Walk.slice,sum_mul,ite_mul,zero_mul]
      conv => rhs; rw [sum_comm]
      exact sum_congr rfl fun j _ => by by_cases hx : v.ok x j <;> simp [hx]
    _ ≤ ∑ t, 1.0001/(n:ℝ) * v.failure ((v.w b).val t) := by
      refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (h.single _ _) ?_
      exact sum_nonneg fun l _ => by split; exact le_rfl; exact v.p.nn l
    _ ≤ _ := by
      rw [← mul_sum,Equiv.sum_comp (v.w b).val v.failure]
      refine (mul_le_mul_of_nonneg_left h.missing (by positivity : 0 ≤ 1.0001/(n:ℝ))).trans ?_
      field_simp
      norm_num

lemma full (v : Walk I n) (x : Fin n) :
    1 ≤ (three v).failure x + (three v).p.mean (lost v x) +
      ∑ t, (three v).p.mean (lastOK v x t) := by
  unfold Walk.failure RouteLaw.Law.mean
  rw [sum_comm (s := univ) (t := univ)
    (f := fun (t : Fin n) (j : I × I × I) => (three v).p.mass j * lastOK v x t j),
     ← sum_add_distrib,← sum_add_distrib]
  apply (three v).p.total.symm.trans_le
  refine sum_le_sum fun j _ => ?_
  have hp := (three v).p.nn j
  by_cases hx : (three v).ok x j
  · by_cases ho : endClean v x j
    · simp [lastOK,lost,hx,ho]
    · have h : v.ok x j.1 := by
        simp only [three,majority] at hx
        unfold endClean at ho
        cases he : v.ok x j.1 <;> simp_all
      simp [lastOK,lost,hx,ho,h]
  · simp [lastOK,lost,hx]
    split <;> simp [hp]

lemma last_upper (h : Caps v) (x t : Fin n) :
    (three v).p.mean (lastOK v x t) ≤ 1.0001/(n:ℝ) := by
  apply last_bound
  intro j b
  apply le_trans _ (h.single ((v.w b).val ((v.w j).val x)) t)
  refine sum_le_sum fun l _ => ?_
  by_cases he : endClean v x (j,b,l) ∧ (three v).ok x (j,b,l) ∧
      ((three v).w (j,b,l)).val x = t
  · have ha : (v.w l).val ((v.w b).val ((v.w j).val x)) = t := he.2.2
    have hb : v.ok ((v.w b).val ((v.w j).val x)) l := he.1
    simp [lastOK,Walk.slice,he,ha,hb]
  · simp only [lastOK,ite_eq_right he,mul_zero]
    exact v.slice_nn _ _ _

lemma last_lower (v : Walk I n) (x t : Fin n) :
    (three v).p.mean (lastOK v x t) ≤ (three v).row x t := by
  refine sum_le_sum fun j _ => ?_
  dsimp only [lastOK,Walk.slice]
  split
  · rename_i he
    rw [ite_eq_left he.2,mul_one]
  · rw [mul_zero]
    split; exact (three v).p.nn j; exact le_rfl

theorem flat (hn : 0 < (n:ℝ)) (h : Caps v) (x : Fin n)
    (hg : (three v).failure x ≤ 0.0005) : (three v).Flat x := by
  have le (t : Fin n) : (three v).p.mean (lastOK v x t) ≤
      min ((three v).row x t) (1/(n:ℝ)) + 0.0001/(n:ℝ) := by
    rw [← min_add_add_right]
    exact le_min ((last_lower v x t).trans (le_add_of_nonneg_right (by positivity)))
      ((last_upper h x t).trans_eq (by rw [← add_div]; norm_num))
  have hh := sum_le_sum (s := univ) fun t _ => le t
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hn.ne'] at hh
  unfold Walk.Flat
  linarith only [hg,full v x,lost_bound hn h x,hh]

end Six.RouteTriple
