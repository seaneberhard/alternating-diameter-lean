import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite row estimates and conditioning at a common image (paper.tex, lines
939–949 and 970–995). All sums use counting measure. The word index need
not be a permutation itself and repeated words are allowed. -/

noncomputable section
open Finset
namespace Six.NestLoss

variable {X W : Type*} [Fintype X] [Fintype W]

/-- Loss when capping entries at twice the uniform density. -/
def loss (n : ℝ) (u : X → ℝ) : ℝ := 1 - ∑ z, min (u z) (2 / n)

/-- The retained continuation row need not contain all of the retained paths. -/
theorem loss_subrow {n : ℝ} (hn : 0 < n) {u v : X → ℝ} (h : ∀ z, v z ≤ u z) :
    loss n u ≤ 1 - ∑ z, v z + n * ∑ z, (v z - 1 / n) ^ 2 := by
  have each (z : X) : v z - n * (v z - 1 / n) ^ 2 ≤ min (u z) (2 / n) := by
    refine le_min ((sub_le_self _ (mul_nonneg hn.le (sq_nonneg _))).trans (h z)) ?_
    by_cases small : v z ≤ 2 / n
    · exact (sub_le_self _ (mul_nonneg hn.le (sq_nonneg _))).trans small
    have above : 1 ≤ n * (v z - 1 / n) := by
      rw [mul_sub, mul_one_div, div_self hn.ne']
      linarith only [(div_lt_iff₀ hn).mp (lt_of_not_ge small)]
    have p : 0 ≤ v z - 1 / n := by
      have : 1 / n ≤ 2 / n := div_le_div_of_nonneg_right (by norm_num) hn.le
      linarith only [this, small]
    linarith only [mul_le_mul_of_nonneg_right above p, show (1:ℝ) / n ≤ 2 / n from div_le_div_of_nonneg_right (by norm_num) hn.le]
  have total := sum_le_sum (s := univ) fun z _ => each z
  rw [sum_sub_distrib, ← mul_sum] at total
  unfold loss
  linarith only [total]

/-- The collision and mass bounds of lines 973–974 can be used separately. -/
theorem loss_second_moment {n : ℝ} (hn : 0 < n) (hc : (Fintype.card X : ℝ) = n)
    {u v : X → ℝ} (h : ∀ z, v z ≤ u z) :
    loss n u ≤ 3 * (1 - ∑ z, v z) + (n * ∑ z, v z ^ 2 - 1) := by
  have expand : n * ∑ z, (v z - 1 / n) ^ 2 =
      n * ∑ z, v z ^ 2 - 2 * ∑ z, v z + 1 := by
    rw [mul_sum]
    have entry (z : X) : n * (v z - 1 / n) ^ 2 = n * v z ^ 2 - 2 * v z + 1 / n := by
      field_simp
      ring
    simp_rw [entry]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_const, card_univ, nsmul_eq_mul, hc, mul_one_div, div_self hn.ne']
  have h' := loss_subrow hn h
  rw [expand] at h'
  linarith only [h']

/-- The loss estimate under an arbitrary finite conditional law of paths. -/
theorem expected_loss {n ε δ : ℝ} (hn : 0 < n) (hc : (Fintype.card X : ℝ) = n)
    (q : W → ℝ) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    {u v : W → X → ℝ} (h : ∀ a z, v a z ≤ u a z)
    (hmass : ∑ a, q a * (1 - ∑ z, v a z) ≤ ε)
    (hcol : ∑ a, q a * (∑ z, v a z ^ 2) ≤ (1 + δ) / n) :
    ∑ a, q a * loss n (u a) ≤ 3 * ε + δ := by
  calc
    _ ≤ ∑ a, (3 * (q a * (1 - ∑ z, v a z)) +
        (n * (q a * (∑ z, v a z ^ 2)) - q a)) := by
      refine sum_le_sum fun a _ => ?_
      exact (mul_le_mul_of_nonneg_left (loss_second_moment hn hc (h a)) (hq a)).trans_eq
        (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hq1]
      linarith only [hmass, (le_div_iff₀ hn).mp hcol]

variable [DecidableEq X]

/-- The unnormalised restriction to words taking x to v. -/
def slice (p : W → ℝ) (w : W → Equiv.Perm X) (x v : X) (a : W) : ℝ :=
  if w a x = v then p a else 0

def row (p : W → ℝ) (w : W → Equiv.Perm X) (x v : X) : ℝ :=
  ∑ a, slice p w x v a

def joint (p : W → ℝ) (w : W → Equiv.Perm X) (x y v t : X) : ℝ :=
  row (slice p w x v) w y t

def condRow (p : W → ℝ) (w : W → Equiv.Perm X) (x v : X) (a : W) : ℝ :=
  slice p w x v a / row p w x v

variable {p : W → ℝ} {w : W → Equiv.Perm X} {x y z v : X} {n η : ℝ}

lemma row_total (p : W → ℝ) (w : W → Equiv.Perm X) (x : X) :
    ∑ v, row p w x v = ∑ a, p a := by
  unfold row slice
  rw [sum_comm]
  simp

omit [Fintype X] in
lemma row_set (p : W → ℝ) (w : W → Equiv.Perm X) (x : X) (J : Finset X) :
    ∑ t ∈ J, row p w x t = ∑ a, if w a x ∈ J then p a else 0 := by
  unfold row slice
  rw [sum_comm]
  simp

omit [Fintype X] in
lemma joint_diagonal (hxy : x ≠ y) (p : W → ℝ) (w : W → Equiv.Perm X) (v : X) :
    joint p w x y v v = 0 := by
  unfold joint row slice
  refine sum_eq_zero fun a _ => ?_
  by_cases h : w a y = v
  · have : w a x ≠ v := fun e => hxy ((w a).injective (e.trans h.symm))
    simp [h, this]
  · simp [h]

omit [Fintype X] in
lemma condRow_total (h : 0 < row p w x v) :
    ∑ a, condRow p w x v a = 1 := by
  unfold condRow
  rw [← sum_div]
  exact div_self h.ne'

omit [Fintype X] in
lemma condRow_nonneg (hp : ∀ a, 0 ≤ p a) (w : W → Equiv.Perm X) (x v : X) (a : W) :
    0 ≤ condRow p w x v a := by
  have hs (b : W) : 0 ≤ slice p w x v b := by
    unfold slice
    split
    · exact hp b
    · exact le_rfl
  exact div_nonneg (hs a) (sum_nonneg fun b _ => hs b)

/-- Clipping a pair distribution at 1/(n(n-1)) suffices for the marginal,
since the diagonal point is absent. -/
theorem marginal_clip (hn : 2 ≤ n) (hc : (Fintype.card X : ℝ) = n) (hxy : x ≠ y)
    (p : W → ℝ) (w : W → Equiv.Perm X) (v : X) :
    (∑ t, min (joint p w x y v t) (1 / (n * (n - 1)))) ≤ min (row p w x v) (1 / n) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  apply le_min
  · calc
      _ ≤ ∑ t, joint p w x y v t := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := row_total _ _ _
  · calc
      _ ≤ ∑ t : X, (1 / (n * (n - 1)) - (if v = t then 1 / (n * (n - 1)) else 0)) := by
        refine sum_le_sum fun t _ => ?_
        by_cases e : v = t
        · subst t
          rw [ite_eq_left rfl, sub_self, joint_diagonal hxy]
          exact min_le_left _ _
        · rw [ite_eq_right e, sub_zero]
          exact min_le_right _ _
      _ = 1 / n := by
        simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
          hc, sum_ite_eq, mem_univ, ite_true]
        field_simp


/-- The lower bound obtained just after the last truncation, line 987. -/
def FlatPair (n η : ℝ) (p : W → ℝ) (w : W → Equiv.Perm X) (x y : X) : Prop :=
  1 - 91 * η ≤ ∑ v, ∑ t, min (joint p w x y v t) (1 / (n * (n - 1)))

lemma flat_single (hn : 2 ≤ n) (hc : (Fintype.card X : ℝ) = n) (hxy : x ≠ y)
    (h : FlatPair n η p w x y) :
    1 - 91 * η ≤ ∑ v, min (row p w x v) (1 / n) :=
  le_trans h (sum_le_sum fun v _ => marginal_clip hn hc hxy p w v)

/-- The set of admissible common images of x and z, line 991. -/
def common (n : ℝ) (p : W → ℝ) (w : W → Equiv.Perm X) (x z : X) : Finset X :=
  univ.filter fun v => 0.9 / n ≤ row p w x v ∧ 0.9 / n ≤ row p w z v

theorem common_card (hn : 0 < n) (hc : (Fintype.card X : ℝ) = n)
    (hx : 1 - 91 * η ≤ ∑ v, min (row p w x v) (1 / n))
    (hz : 1 - 91 * η ≤ ∑ v, min (row p w z v) (1 / n)) :
    (1 - 1820 * η) * n ≤ ((common n p w x z).card : ℝ) := by
  have each (v : X) : min (row p w x v) (1 / n) * n + min (row p w z v) (1 / n) * n ≤
      1.9 + (if 0.9 / n ≤ row p w x v ∧ 0.9 / n ≤ row p w z v then (0.1:ℝ) else 0) := by
    have h (a : X) : min (row p w a v) (1 / n) * n ≤ 1 :=
      (le_div_iff₀ hn).mp (min_le_right _ _)
    have h' (a : X) (ha : ¬ 0.9 / n ≤ row p w a v) :
        min (row p w a v) (1 / n) * n ≤ 0.9 :=
      (le_div_iff₀ hn).mp ((min_le_left _ _).trans (lt_of_not_ge ha).le)
    by_cases ex : 0.9 / n ≤ row p w x v
    · by_cases ez : 0.9 / n ≤ row p w z v
      · rw [ite_eq_left ⟨ex, ez⟩]
        linarith only [h x, h z]
      · rw [ite_eq_right (fun e => ez e.2)]
        linarith only [h x, h' z ez]
    · rw [ite_eq_right (fun e => ex e.1)]
      linarith only [h' x ex, h z]
  have total := sum_le_sum (s := univ) fun v _ => each v
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_filter,
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, hc] at total
  unfold common
  linarith only [total, mul_le_mul_of_nonneg_right hx hn.le, mul_le_mul_of_nonneg_right hz hn.le]

/-- Excess mass of the v-th slice of the pair law. -/
def excess (n : ℝ) (p : W → ℝ) (w : W → Equiv.Perm X) (x y v : X) : ℝ :=
  ∑ t, (joint p w x y v t - min (joint p w x y v t) (1 / (n * (n - 1))))

lemma excess_nonneg (n : ℝ) (p : W → ℝ) (w : W → Equiv.Perm X) (x y v : X) :
    0 ≤ excess n p w x y v :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (min_le_left _ _)

lemma excess_total (hp1 : ∑ a, p a = 1) (h : FlatPair n η p w x y) (S : Finset X) :
    ∑ v ∈ S, excess n p w x y v ≤ 91 * η := by
  calc
    _ ≤ ∑ v, excess n p w x y v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => excess_nonneg _ _ _ _ _ _
    _ ≤ _ := by
      have htot : ∑ v, ∑ t, joint p w x y v t = 1 := by
        have he (v : X) : ∑ t, joint p w x y v t = row p w x v := row_total _ _ _
        simp_rw [he]
        rw [row_total, hp1]
      simp only [excess, sum_sub_distrib, htot]
      unfold FlatPair at h
      linarith only [h]

/-- The target word is held fixed at this step. The bad mass can be charged
to the entire slice, since it will be summed over v only once. -/
lemma condRow_event (hn : 2 ≤ n) (hv : 0.9 / n ≤ row p w x v) (y : X) (J : Finset X) :
    (∑ b, if w b y ∈ J then condRow p w x v b else 0) ≤
      (excess n p w x y v + (J.card:ℝ) * (1 / (n * (n - 1)))) / (0.9 / n) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have ht : 0 < 0.9 / n := by positivity
  have hs : (∑ t ∈ J, joint p w x y v t) ≤
      excess n p w x y v + (J.card:ℝ) * (1 / (n * (n - 1))) := by
    calc
      _ = ∑ t ∈ J, ((joint p w x y v t - min (joint p w x y v t) (1 / (n * (n - 1)))) +
            min (joint p w x y v t) (1 / (n * (n - 1)))) := by simp
      _ ≤ _ := by
        rw [sum_add_distrib]
        refine add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ J)
          (fun _ _ _ => sub_nonneg.mpr (min_le_left _ _))) ?_
        simpa only [sum_const, nsmul_eq_mul] using
          (sum_le_sum (s := J) fun t _ => min_le_right (joint p w x y v t) (1 / (n * (n - 1))))
  calc
    _ = (∑ t ∈ J, joint p w x y v t) / row p w x v := by
      rw [show (∑ t ∈ J, joint p w x y v t) = _ from row_set (slice p w x v) w y J, sum_div]
      refine sum_congr rfl fun b _ => ?_
      unfold condRow
      split <;> simp
    _ ≤ _ := div_le_div₀ (add_nonneg (excess_nonneg _ _ _ _ _ _) (by positivity)) hs ht hv

/-- Probability of a pair (a,b), choosing the common image uniformly, then
choosing an independent word from each of the two fibres above that image.
The permutation applied is (w a)⁻¹ * w b, in the usual order of composition. -/
def routeWeight (n : ℝ) (p : W → ℝ) (w : W → Equiv.Perm X) (x z : X) (a b : W) : ℝ :=
  (∑ v ∈ common n p w x z, condRow p w z v a * condRow p w x v b) /
    ((common n p w x z).card : ℝ)

lemma route_nonneg (hp : ∀ a, 0 ≤ p a) (n : ℝ) (w : W → Equiv.Perm X) (x z : X) (a b : W) :
    0 ≤ routeWeight n p w x z a b :=
  div_nonneg (sum_nonneg fun _ _ =>
    mul_nonneg (condRow_nonneg hp _ _ _ _) (condRow_nonneg hp _ _ _ _)) (by positivity)

lemma route_support {a b : W} (h : routeWeight n p w x z a b ≠ 0) :
    ((w a)⁻¹ * w b) x = z := by
  have equal : w b x = w a z := by
    by_contra he
    apply h
    unfold routeWeight
    refine div_eq_zero_iff.mpr (Or.inl (sum_eq_zero fun v _ => ?_))
    by_cases h' : w b x = v
    · have h'' : w a z ≠ v := fun t => he (h'.trans t.symm)
      simp [condRow, slice, h'']
    · simp [condRow, slice, h']
  simp [Equiv.Perm.mul_apply, equal]

lemma route_sum (n : ℝ) (p : W → ℝ) (w : W → Equiv.Perm X) (x z : X) (f : W → W → ℝ) :
    (∑ a, ∑ b, routeWeight n p w x z a b * f a b) =
      (∑ v ∈ common n p w x z, ∑ a, condRow p w z v a *
        (∑ b, condRow p w x v b * f a b)) / ((common n p w x z).card : ℝ) := by
  simp only [routeWeight, div_mul_eq_mul_div, ← sum_div, sum_mul]
  congr 1
  calc
    _ = ∑ a, ∑ v ∈ common n p w x z, ∑ b,
        condRow p w z v a * condRow p w x v b * f a b :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by rw [sum_comm]; simp only [mul_sum, mul_assoc]

lemma route_total (hn : 0 < n) (hG : 0 < ((common n p w x z).card : ℝ)) :
    ∑ a, ∑ b, routeWeight n p w x z a b = 1 := by
  have ht : 0 < 0.9 / n := by positivity
  have step (v : X) (hv : v ∈ common n p w x z) :
      (∑ a, condRow p w z v a * (∑ b, condRow p w x v b)) = 1 := by
    obtain ⟨hx, hz⟩ := (mem_filter.mp hv).2
    rw [condRow_total (ht.trans_le hx)]
    simp only [mul_one, condRow_total (ht.trans_le hz)]
  have e := route_sum n p w x z (fun _ _ => 1)
  simp only [mul_one] at e
  rw [e, sum_congr rfl step, sum_const, nsmul_eq_mul, mul_one, div_self hG.ne']

private theorem price {G j : ℝ} (hn : 2 ≤ n) (hη : 0 ≤ η) (hG : 0.9 * n ≤ G) (hj : 0 ≤ j) :
    ((91 * η + G * (j * (1 / (n * (n - 1))))) / (0.9 / n)) / G ≤
      200 * η + 4 * j / n := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hG0 : 0 < G := by linarith
  have e : 91 * η ≤ 200 * η * G * (0.9 / n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn0]
    linarith only [mul_le_mul_of_nonneg_left hG hη, mul_nonneg hη hn0.le]
  have cap : 1 / (n * (n - 1)) ≤ (4 / n) * (0.9 / n) := by
    field_simp
    linarith
  have f : G * (j * (1 / (n * (n - 1)))) ≤ 4 * j / n * G * (0.9 / n) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cap hj) hG0.le).trans_eq ?_
    ring
  rw [div_le_iff₀ hG0, div_le_iff₀ (by positivity : 0 < 0.9 / n)]
  linarith only [e, f]

/-- The extra-letter bound for a fixed source pair and any target set,
including sets that meet the already fixed letters. -/
theorem route_event (hn : 2 ≤ n) (hη : 0 ≤ η) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (hG : 0.9 * n ≤ ((common n p w x z).card : ℝ)) (hy : FlatPair n η p w x y)
    (J : Finset X) :
    (∑ a, ∑ b, if ((w a)⁻¹ * w b) y ∈ J then routeWeight n p w x z a b else 0) ≤
      200 * η + 4 * (J.card:ℝ) / n := by
  let G := common n p w x z
  have hn0 : 0 < n := by linarith
  have ht : 0 < 0.9 / n := by positivity
  let f (a b : W) : ℝ := if ((w a)⁻¹ * w b) y ∈ J then 1 else 0
  let c : ℝ := (J.card:ℝ) * (1 / (n * (n - 1)))
  have one (v : X) (hv : v ∈ G) (a : W) :
      (∑ b, condRow p w x v b * f a b) ≤ (excess n p w x y v + c) / (0.9 / n) := by
    have mem (b : W) : ((w a)⁻¹ * w b) y ∈ J ↔ w b y ∈ J.image (w a) := by
      rw [Equiv.Perm.mul_apply]
      constructor
      · exact fun h => mem_image.mpr ⟨_, h, by simp⟩
      · intro h
        obtain ⟨t, hJ, ht'⟩ := mem_image.mp h
        rw [← ht']
        simpa using hJ
    have e := condRow_event hn (mem_filter.mp hv).2.1 y (J.image (w a))
    rw [card_image_of_injective _ (w a).injective] at e
    simpa only [f, mem, mul_ite, mul_one, mul_zero, c] using e
  have step (v : X) (hv : v ∈ G) :
      (∑ a, condRow p w z v a * (∑ b, condRow p w x v b * f a b)) ≤
        (excess n p w x y v + c) / (0.9 / n) := by
    calc
      _ ≤ ∑ a, condRow p w z v a * ((excess n p w x y v + c) / (0.9 / n)) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (one v hv a) (condRow_nonneg hp _ _ _ _)
      _ = _ := by rw [← sum_mul, condRow_total (ht.trans_le (mem_filter.mp hv).2.2), one_mul]
  have e := route_sum n p w x z f
  have eq : (∑ a, ∑ b, if ((w a)⁻¹ * w b) y ∈ J then routeWeight n p w x z a b else 0) =
      ∑ a, ∑ b, routeWeight n p w x z a b * f a b := by
    simp only [f, mul_ite, mul_one, mul_zero]
  rw [eq, e]
  calc
    _ ≤ (∑ v ∈ G, (excess n p w x y v + c) / (0.9 / n)) / (G.card:ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum step) (by positivity)
    _ ≤ ((91 * η + (G.card:ℝ) * c) / (0.9 / n)) / (G.card:ℝ) := by
      rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (add_le_add_left (excess_total hp1 hy G) _) ht.le) (by positivity)
    _ ≤ _ := price hn hη hG (by positivity)

/-- From a clipped lower bound for every pair law, construct the routing
law of lines 989–995. All of its words are quotients of two input words. -/
theorem route_law (hn : 2 ≤ n) (hc : (Fintype.card X : ℝ) = n)
    (hη : 0 ≤ η) (hsmall : η ≤ 1 / 18200)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    {U F : Set X} (hU : ∀ s ∈ U, ∃ t ∈ U, s ≠ t)
    (hfix : ∀ a, ∀ i ∈ F, w a i = i)
    (hpair : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → FlatPair n η p w s t)
    (hx : x ∈ U) (hz : z ∈ U) :
    ∃ μ : W → W → ℝ,
      (∀ a b, 0 ≤ μ a b) ∧ (∑ a, ∑ b, μ a b = 1) ∧
      (∀ a b, μ a b ≠ 0 → ((w a)⁻¹ * w b) x = z ∧
        ∀ i ∈ F, ((w a)⁻¹ * w b) i = i) ∧
      ∀ y ∈ U, x ≠ y → ∀ J : Finset X,
        (∑ a, ∑ b, if ((w a)⁻¹ * w b) y ∈ J then μ a b else 0) ≤
          200 * η + 4 * (J.card:ℝ) / n := by
  have hn0 : 0 < n := by linarith
  have single (s : X) (hs : s ∈ U) : 1 - 91 * η ≤ ∑ v, min (row p w s v) (1 / n) := by
    obtain ⟨t, ht, hst⟩ := hU s hs
    exact flat_single hn hc hst (hpair s hs t ht hst)
  have hG : 0.9 * n ≤ ((common n p w x z).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [hsmall]) hn0.le)
      (common_card hn0 hc (single x hx) (single z hz))
  refine ⟨routeWeight n p w x z, route_nonneg hp n w x z, route_total hn0
    (lt_of_lt_of_le (by positivity) hG), ?_, ?_⟩
  · intro a b hab
    refine ⟨route_support hab, ?_⟩
    intro i hi
    rw [Equiv.Perm.mul_apply, hfix b i hi]
    exact (w a).symm_apply_eq.mpr (hfix a i hi).symm
  · intro y hy hxy J
    exact route_event hn hη hp hp1 hG (hpair x hx y hy hxy) J

end Six.NestLoss


namespace Six.NestLoss

/-! The fifteen restricted transitions (paper.tex lines 981–989). We use
squared norms to avoid introducing square roots into the induction. -/

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- A common row index set, with trajectories leaving it discarded. -/
def step (U : Finset T) (K : T → T → ℝ) (r : T → ℝ) (j : T) : ℝ :=
  if j ∈ U then ∑ i, r i * K i j else 0

def walk (U : Finset T) (K : T → T → ℝ) (s : T) : ℕ → T → ℝ
  | 0 => fun j => if s = j then 1 else 0
  | k+1 => step U K (walk U K s k)

def deviation (N : ℝ) (K : T → T → ℝ) (r : T → ℝ) (j : T) : ℝ :=
  ∑ i, r i * (K i j - 1 / N)

/-- The only estimates needed on the retained kernel are the mass on
good pairs, subprobability, and the squared Hilbert–Schmidt error. -/
structure KernelBound (U : Finset T) (K : T → T → ℝ) (N ε η : ℝ) : Prop where
  card : (Fintype.card T : ℝ) = N
  pos : 0 < N
  small : ε ^ 2 ≤ 1 / 6
  eta : 0 ≤ η
  nonneg : ∀ i j, 0 ≤ K i j
  lower : ∀ i ∈ U, 1 - 6 * η ≤ ∑ j ∈ U, K i j
  upper : ∀ i ∈ U, ∑ j ∈ U, K i j ≤ 1
  hs : (∑ i, ∑ j, (K i j - 1 / N) ^ 2) ≤ ε ^ 2

structure RowBound (U : Finset T) (N ε η : ℝ) (k : ℕ) (r : T → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ r i
  support : ∀ i, i ∉ U → r i = 0
  lower : 1 - (k:ℝ) * 6 * η ≤ ∑ i, r i
  upper : ∑ i, r i ≤ 1
  sq : (∑ i, r i ^ 2) ≤ 3 / N + (2 * ε ^ 2)^k

variable {U : Finset T} {K : T → T → ℝ} {r : T → ℝ} {N ε η : ℝ} {k : ℕ}

lemma step_total (U : Finset T) (K : T → T → ℝ) (r : T → ℝ) :
    (∑ j, step U K r j) = ∑ i, r i * ∑ j ∈ U, K i j := by
  unfold step
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_comm]
  simp_rw [mul_sum]

omit [DecidableEq T] in
lemma deviation_sq (h : KernelBound U K N ε η) (r : T → ℝ) :
    (∑ j, deviation N K r j ^ 2) ≤ (∑ i, r i ^ 2) * ε ^ 2 := by
  calc
    _ ≤ ∑ j, (∑ i, r i ^ 2) * (∑ i, (K i j - 1 / N) ^ 2) :=
      sum_le_sum fun j _ => sum_mul_sq_le_sq_mul_sq univ r (fun i => K i j - 1 / N)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      exact mul_le_mul_of_nonneg_left h.hs (sum_nonneg fun i _ => sq_nonneg _)

lemma step_nonneg (h : KernelBound U K N ε η) (hr : RowBound U N ε η k r) (j : T) :
    0 ≤ step U K r j := by
  unfold step
  split
  · exact sum_nonneg fun i _ => mul_nonneg (hr.nonneg i) (h.nonneg i j)
  · exact le_rfl

lemma step_upper (h : KernelBound U K N ε η) (hr : RowBound U N ε η k r) (j : T) :
    step U K r j ≤ 1 / N + deviation N K r j := by
  have hc : (∑ i, r i) * (1 / N) ≤ 1 / N := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hr.upper (div_nonneg zero_le_one h.pos.le)
  calc
    _ ≤ ∑ i, r i * K i j := by
      unfold step
      split
      · exact le_rfl
      · exact sum_nonneg fun i _ => mul_nonneg (hr.nonneg i) (h.nonneg i j)
    _ ≤ _ := by
      simp only [deviation, mul_sub, sum_sub_distrib, ← sum_mul]
      linarith only [hc]

theorem next_row (h : KernelBound U K N ε η) (hr : RowBound U N ε η k r) :
    RowBound U N ε η (k+1) (step U K r) := by
  have hN := h.pos
  refine ⟨step_nonneg h hr, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [step, hi]
  · rw [step_total]
    calc
      _ ≤ (∑ i, r i) * (1 - 6 * η) := by
        push_cast
        linarith only [hr.lower, mul_le_mul_of_nonneg_right hr.upper h.eta]
      _ ≤ _ := by
        rw [sum_mul]
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ U
        · exact mul_le_mul_of_nonneg_left (h.lower i hi) (hr.nonneg i)
        · simp [hr.support i hi]
  · rw [step_total]
    refine le_trans (sum_le_sum fun i _ => ?_) hr.upper
    by_cases hi : i ∈ U
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (h.upper i hi) (hr.nonneg i)
    · simp [hr.support i hi]
  · calc
      _ ≤ ∑ j, (2 * (1 / N)^2 + 2 * (deviation N K r j)^2) := by
        refine sum_le_sum fun j _ => ?_
        apply le_trans (pow_le_pow_left₀ (step_nonneg h hr j) (step_upper h hr j) 2)
        nlinarith only [sq_nonneg (1 / N - deviation N K r j)]
      _ ≤ 2 / N + 2 * ((3 / N + (2 * ε ^ 2)^k) * ε ^ 2) := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, h.card, ← mul_sum]
        have he : N * (2 * (1 / N)^2) = 2 / N := by field_simp
        rw [he]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((deviation_sq h r).trans (mul_le_mul_of_nonneg_right hr.sq (sq_nonneg _)))
          (by norm_num))
      _ ≤ _ := by
        rw [pow_succ _ k]
        have e : 6 * ε ^ 2 ≤ 1 := by linarith only [h.small]
        have f := mul_le_mul_of_nonneg_right e (show 0 ≤ 1 / N by positivity)
        simp only [div_eq_mul_inv] at f ⊢
        linarith only [f]

theorem walk_bound (h : KernelBound U K N ε η) {s : T} (hs : s ∈ U) (k : ℕ) :
    RowBound U N ε η k (walk U K s k) := by
  induction k with
  | zero =>
    have hp := h.pos
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      simp only [walk]
      split <;> norm_num
    · intro i hi
      have : s ≠ i := fun e => hi (e ▸ hs)
      simp [walk, this]
    · simp [walk]
    · simp [walk]
    · simp [walk, ite_pow]
      positivity
  | succ k ih => exact next_row h ih

/-- In the last step, the total excess above uniform is at most η.
Here (2ε²)^14 ≤ 1/N and 2ε ≤ η eventually for ε = n^(-.085),
η = n^(-.08), N = n(n-1), as in the paper. -/
theorem walk_clip (h : KernelBound U K N ε η) {s : T} (hs : s ∈ U)
    (hdecay : (2 * ε ^ 2)^14 ≤ 1 / N) (hgap : 4 * ε ^ 2 ≤ η ^ 2) :
    1 - 91 * η ≤ ∑ j, min (walk U K s 15 j) (1 / N) := by
  let r := walk U K s 14
  have hr : RowBound U N ε η 14 r := walk_bound h hs 14
  have hp := h.pos
  have norm : (∑ i, r i ^ 2) ≤ 4 / N := by
    have e := hr.sq
    simp only [div_eq_mul_inv] at e hdecay ⊢
    linarith only [e, hdecay]
  let over (j : T) := step U K r j - min (step U K r j) (1 / N)
  have one (j : T) : over j ^ 2 ≤ deviation N K r j ^ 2 := by
    unfold over
    by_cases hj : step U K r j ≤ 1 / N
    · rw [min_eq_left hj, sub_self, zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      exact sq_nonneg _
    · rw [min_eq_right (le_of_not_ge hj)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge hj))
        (by linarith only [step_upper h hr j]) 2
  have overSq : (∑ j, over j) ^ 2 ≤ η ^ 2 := by
    have cs := sum_mul_sq_le_sq_mul_sq univ over (fun _ => (1:ℝ))
    simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul, h.card] at cs
    calc
      _ ≤ (∑ j, over j ^ 2) * N := cs
      _ ≤ ((4 / N) * ε ^ 2) * N := by
        apply mul_le_mul_of_nonneg_right _ hp.le
        exact (sum_le_sum (fun j _ => one j)).trans
          ((deviation_sq h r).trans (mul_le_mul_of_nonneg_right norm (sq_nonneg _)))
      _ = 4 * ε ^ 2 := by field_simp
      _ ≤ _ := hgap
  have overSum : ∑ j, over j ≤ η := by nlinarith only [overSq, h.eta]
  unfold over at overSum
  rw [sum_sub_distrib] at overSum
  have mass := (next_row h hr).lower
  norm_num at mass
  change 1 - 91 * η ≤ ∑ j, min (step U K r j) (1 / N)
  linarith only [overSum, mass]

end Six.NestLoss

namespace Six.NestLoss

/-! Dominating the retained subrow by the law on ordinary products. -/

variable {X W : Type*}

abbrev Pair (X : Type*) := {t : X × X // t.1 ≠ t.2}

def actPair (g : Equiv.Perm X) (s : Pair X) : Pair X :=
  ⟨(g s.1.1, g s.1.2), fun he => s.2 (g.injective he)⟩

def wordMass (p : W → ℝ) : (k : ℕ) → (Fin k → W) → ℝ
  | 0, _ => 1
  | k+1, a => p (a 0) * wordMass p k (fun i => a i.succ)

def wordPerm (w : W → Equiv.Perm X) : (k : ℕ) → (Fin k → W) → Equiv.Perm X
  | 0, _ => 1
  | k+1, a => w (a 0) * wordPerm w k (fun i => a i.succ)

variable {p : W → ℝ} {w : W → Equiv.Perm X}

lemma wordMass_nonneg (hp : ∀ a, 0 ≤ p a) (k : ℕ) (a : Fin k → W) :
    0 ≤ wordMass p k a := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (hp _) (ih _)

lemma wordPerm_fix {F : Set X} (h : ∀ a, ∀ i ∈ F, w a i = i) (k : ℕ) (a : Fin k → W)
    (i : X) (hi : i ∈ F) : wordPerm w k a i = i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPerm, Equiv.Perm.mul_apply, ih, h _ i hi]

variable [Fintype W]

private lemma sum_cons {k : ℕ} (f : (Fin (k+1) → W) → ℝ) :
    ∑ a, f a = ∑ b : W, ∑ c : Fin k → W, f (Fin.cons b c) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => W)), Fintype.sum_prod_type]
  rfl

lemma wordMass_total (hp : ∑ a, p a = 1) (k : ℕ) :
    ∑ a, wordMass p k a = 1 := by
  induction k with
  | zero => simp [wordMass]
  | succ k ih =>
    rw [sum_cons]
    simp only [wordMass, Fin.cons_zero, Fin.cons_succ, ← mul_sum, ih, mul_one, hp]

variable [DecidableEq X]

def pairLaw (p : W → ℝ) (w : W → Equiv.Perm X) (s j : Pair X) : ℝ :=
  ∑ a, if actPair (w a) s = j then p a else 0

lemma pairLaw_nonneg (hp : ∀ a, 0 ≤ p a) (w : W → Equiv.Perm X) (s j : Pair X) :
    0 ≤ pairLaw p w s j :=
  sum_nonneg fun a _ => by split <;> [exact hp a; exact le_rfl]

lemma pairLaw_joint (p : W → ℝ) (w : W → Equiv.Perm X) (s j : Pair X) :
    pairLaw p w s j = joint p w s.1.1 s.1.2 j.1.1 j.1.2 := by
  unfold pairLaw joint row slice
  refine sum_congr rfl fun a _ => ?_
  have e : actPair (w a) s = j ↔ w a s.1.1 = j.1.1 ∧ w a s.1.2 = j.1.2 := by
    rw [Subtype.ext_iff, Prod.ext_iff]
    rfl
  by_cases h : w a s.1.2 = j.1.2 <;> simp [e, h]

variable [Fintype X]

lemma pairLaw_succ (p : W → ℝ) (w : W → Equiv.Perm X) (s j : Pair X) (k : ℕ) :
    pairLaw (wordMass p (k+1)) (wordPerm w (k+1)) s j =
      ∑ i, pairLaw (wordMass p k) (wordPerm w k) s i * pairLaw p w i j := by
  have act (g h : Equiv.Perm X) : actPair (g * h) s = actPair g (actPair h s) := rfl
  unfold pairLaw
  rw [sum_cons, sum_comm]
  simp only [wordMass, wordPerm, Fin.cons_zero, Fin.cons_succ, act]
  conv_rhs =>
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true, mul_sum, mul_ite, mul_zero]
  simp only [mul_comm]

theorem walk_dominated {U : Finset (Pair X)} {K : Pair X → Pair X → ℝ} {N ε η : ℝ}
    (hp : ∀ a, 0 ≤ p a) (h : KernelBound U K N ε η)
    (hdom : ∀ i j, K i j ≤ pairLaw p w i j)
    {s : Pair X} (k : ℕ) (j : Pair X) :
    walk U K s k j ≤ pairLaw (wordMass p k) (wordPerm w k) s j := by
  induction k generalizing j with
  | zero =>
    have he : actPair (1 : Equiv.Perm X) s = s := rfl
    simp [walk, pairLaw, wordMass, wordPerm, he]
  | succ k ih =>
    rw [walk, step]
    split
    · rw [pairLaw_succ]
      exact sum_le_sum fun i _ =>
        mul_le_mul (ih i) (hdom i j) (h.nonneg _ _)
          (pairLaw_nonneg (wordMass_nonneg hp k) _ _ _)
    · exact pairLaw_nonneg (wordMass_nonneg hp _) _ _ _

lemma sum_pair (f : X → X → ℝ) (hz : ∀ i, f i i = 0) :
    (∑ j : Pair X, f j.1.1 j.1.2) = ∑ i, ∑ j, f i j := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun t : X × X => t.1 ≠ t.2)
    (fun t => f t.1 t.2)
  have hdiag : (∑ t : {t : X × X // ¬ t.1 ≠ t.2}, f t.1.1 t.1.2) = 0 := by
    refine sum_eq_zero fun t _ => ?_
    rw [not_ne_iff.mp t.property, hz]
  rw [hdiag, add_zero, Fintype.sum_prod_type] at he
  exact he

lemma card_pair {n : ℝ} (hc : (Fintype.card X : ℝ) = n) :
    (Fintype.card (Pair X) : ℝ) = n * (n - 1) := by
  have he := sum_pair (fun i j : X => 1 - (if i = j then (1:ℝ) else 0)) (by simp)
  have one (i : Pair X) : 1 - (if i.1.1 = i.1.2 then (1:ℝ) else 0) = 1 := by
    simp [i.property]
  simp only [one, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, hc,
    sum_ite_eq, mem_univ, ite_true] at he
  rw [he]; ring

/-- The restricted kernel and the two numerical estimates suffice for the
clipped joint law of fifteen ordinary words (paper.tex lines 981–989). -/
theorem flat_of_kernel {U : Finset (Pair X)} {K : Pair X → Pair X → ℝ} {n ε η : ℝ}
    (hp : ∀ a, 0 ≤ p a) (h : KernelBound U K (n * (n - 1)) ε η)
    (hdom : ∀ i j, K i j ≤ pairLaw p w i j)
    (hdecay : (2 * ε ^ 2)^14 ≤ 1 / (n * (n - 1))) (hgap : 4 * ε ^ 2 ≤ η ^ 2)
    {s : Pair X} (hs : s ∈ U) :
    FlatPair n η (wordMass p 15) (wordPerm w 15) s.1.1 s.1.2 := by
  let f (v t : X) := min (joint (wordMass p 15) (wordPerm w 15) s.1.1 s.1.2 v t)
    (1 / (n * (n - 1)))
  have diag (i : X) : f i i = 0 := by
    unfold f
    rw [joint_diagonal s.2, min_eq_left (div_nonneg zero_le_one h.pos.le)]
  change 1 - 91 * η ≤ ∑ i, ∑ j, f i j
  rw [← sum_pair f diag]
  refine (walk_clip h hs hdecay hgap).trans (sum_le_sum fun j _ => ?_)
  have e := walk_dominated hp h hdom (s := s) 15 j
  rw [pairLaw_joint] at e
  exact min_le_min e le_rfl

end Six.NestLoss


namespace Six.NestLoss

/-! Markov estimates for both the large domain (lines 945–949) and the
conditional loss at a candidate (line 977). -/

variable {X W : Type*} [Fintype X] [Fintype W] {n η : ℝ}

theorem loss_nonneg {u : X → ℝ} (h : ∑ z, u z ≤ 1) : 0 ≤ loss n u :=
  sub_nonneg.mpr ((sum_le_sum fun _ _ => min_le_left _ _).trans h)

theorem candidate_markov {ε δ : ℝ} (hn : 0 < n) (hc : (Fintype.card X : ℝ) = n)
    (q : W → ℝ) (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    {u v : W → X → ℝ} (hrow : ∀ a, ∑ z, u a z ≤ 1) (h : ∀ a z, v a z ≤ u a z)
    (hmass : ∑ a, q a * (1 - ∑ z, v a z) ≤ ε)
    (hcol : ∑ a, q a * (∑ z, v a z ^ 2) ≤ (1 + δ) / n) :
    (∑ a, if η < loss n (u a) then q a else 0) * η ≤ 3 * ε + δ := by
  rw [sum_mul]
  refine le_trans (sum_le_sum fun a _ => ?_) (expected_loss hn hc q hq hq1 h hmass hcol)
  split
  · exact mul_le_mul_of_nonneg_left (by assumption : η < loss n (u a)).le (hq a)
  · rw [zero_mul]
    exact mul_nonneg (hq a) (loss_nonneg (hrow a))

def goodLetters (n η : ℝ) (K : X → X → ℝ) : Finset X :=
  univ.filter fun x => loss n (K x) ≤ η

lemma mem_goodLetters {K : X → X → ℝ} {x : X} :
    x ∈ goodLetters n η K ↔ loss n (K x) ≤ η := by
  simp [goodLetters]

variable [DecidableEq X]

lemma bad_card_mass (n η : ℝ) (K : X → X → ℝ) (hrow : ∀ x, ∑ z, K x z ≤ 1) :
    (((goodLetters n η K)ᶜ.card : ℝ) * η) ≤ ∑ x, loss n (K x) := by
  calc
    _ = ∑ _x ∈ (goodLetters n η K)ᶜ, η := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ (goodLetters n η K)ᶜ, loss n (K x) := by
      refine sum_le_sum fun x hx => (lt_of_not_ge ?_).le
      exact fun h => (mem_compl.mp hx) (mem_goodLetters.mpr h)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => loss_nonneg (hrow x)

/-- For a fixed pair of conjugates, the discarded mass and the squared
Hilbert–Schmidt error together bound the number of exceptional letters. -/
theorem good_size (hn : 0 < n) (hη : 0 < η) (K : X → X → ℝ)
    (hrow : ∀ x, ∑ z, K x z ≤ 1)
    (hb : (∑ x, (1 - ∑ z, K x z)) + n * (∑ x, ∑ z, (K x z - 1 / n) ^ 2) ≤ η ^ 2 * n) :
    ((goodLetters n η K)ᶜ.card : ℝ) ≤ η * n := by
  apply le_of_mul_le_mul_right _ hη
  refine le_trans (bad_card_mass n η K hrow) ?_
  calc
    _ ≤ ∑ x, (1 - ∑ z, K x z + n * ∑ z, (K x z - 1 / n) ^ 2) :=
      sum_le_sum fun _ _ => loss_subrow hn (fun _ => le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      linarith only [hb]

end Six.NestLoss
