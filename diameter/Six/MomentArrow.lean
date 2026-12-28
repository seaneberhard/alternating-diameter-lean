import Faster.Arrow

/-!
# Exposing the remaining arrows after the common fixed letters have been removed

Paper, lines 391–424. This variant of `Reduction.ReadArrows` avoids indexing equality
patterns. A fresh moving endpoint has weight n^(-1/2), a fresh fixed endpoint has
weight n^(-.677). No fixed endpoint can be shared by the two remaining tuples.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading
namespace Six.MomentArrow

variable {n q h p : ℕ} (T : Equiv.Perm (Fin n))

def loops (D : Finset (Fin n)) := D.filter (fun x => T x = x)

def cost (D : Finset (Fin n)) : ℝ :=
  -(D.card : ℝ) / 2 - (177/1000 : ℝ) * (loops T D).card

def weight (D : Finset (Fin n)) : ℝ := (n : ℝ) ^ cost T D

lemma weight_nn (D : Finset (Fin n)) : 0 ≤ weight T D :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

lemma cost_anti {D D' : Finset (Fin n)} (sub : D ⊆ D') :
    cost T D' ≤ cost T D := by
  have sub' : loops T D ⊆ loops T D' := filter_subset_filter _ sub
  unfold cost
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub),
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub')]

lemma step (hn : 1 ≤ n)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ))
    (D : Finset (Fin n)) :
    (∑ x, weight T (insert x (insert (T x) D))) ≤ weight T D * (2 * D.card + 2) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  let U (x : Fin n) := insert x (insert (T x) D)
  let b (x : Fin n) := (n:ℝ) ^ (cost T (U x) - cost T D)
  let w := (n:ℝ) ^ (-(677/1000:ℝ))
  have point (x : Fin n) :
      b x ≤ bit (x ∈ D) + bit (T x ∈ D) + w * bit (T x = x) + (n:ℝ)⁻¹ := by
    have hlo := mul_nonneg (show 0 ≤ w by unfold w; positivity) (bit_pos (T x = x))
    have sub : D ⊆ U x := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    have bound (a : ℝ) (le : cost T (U x) - cost T D ≤ a) :
        b x ≤ (n:ℝ)^a := rpow_le_rpow_of_exponent_le one le
    have low : b x ≤ 1 := (bound 0 (sub_nonpos.mpr (cost_anti T sub))).trans_eq (rpow_zero _)
    by_cases hx : x ∈ D
    · rw [bit_yes hx]
      exact low.trans (((le_add_of_nonneg_right (bit_pos _)).trans
        (le_add_of_nonneg_right hlo)).trans (le_add_of_nonneg_right (by positivity)))
    rw [bit_no hx, zero_add]
    by_cases ht : T x ∈ D
    · rw [bit_yes ht]
      exact low.trans ((le_add_of_nonneg_right hlo).trans (le_add_of_nonneg_right (by positivity)))
    rw [bit_no ht, zero_add]
    by_cases he : T x = x
    · rw [bit_yes he, mul_one]
      refine (bound (-(677/1000:ℝ)) ?_).trans (le_add_of_nonneg_right (by positivity))
      have eq : U x = insert x D := by simp [U, he]
      have hf : loops T (U x) = insert x (loops T D) := by
        simp [eq,loops,filter_insert,he]
      have hm : x ∉ loops T D := fun h => hx (mem_filter.mp h).1
      unfold cost
      rw [hf,eq,card_insert_of_notMem hm,card_insert_of_notMem hx]
      push_cast
      linarith
    have hf : x ∉ insert (T x) D := by simp [hx, Ne.symm he]
    refine (bound (-1) ?_).trans ((rpow_neg_one _).le.trans (le_add_of_nonneg_left hlo))
    have sub' : loops T D ⊆ loops T (U x) := filter_subset_filter _ sub
    have eq : (U x).card = D.card + 1 + 1 := by
      rw [show U x = insert x (insert (T x) D) from rfl,card_insert_of_notMem hf,
        card_insert_of_notMem ht]
    unfold cost
    rw [eq]
    push_cast
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card sub')]
  have split (x : Fin n) : weight T (U x) = weight T D * b x := by
    unfold weight b
    rw [← rpow_add np, add_sub_cancel]
  have old : (∑ x, bit (x ∈ D)) = (D.card : ℝ) := by
    rw [bit_sum, show univ.filter (fun x => x ∈ D) = D by ext; simp]
  have fixed : w * ((loops T univ).card:ℝ) ≤ 1 := by
    unfold w
    refine (mul_le_mul_of_nonneg_left hfix (by positivity)).trans_eq ?_
    rw [← rpow_add np,neg_add_cancel,rpow_zero]
  change (∑ x, weight T (U x)) ≤ _
  simp_rw [split]
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => point x).trans ?_) (weight_nn T D)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    Equiv.sum_comp T (fun x => bit (x ∈ D)),old,← mul_sum,bit_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ np.ne']
  unfold loops at fixed
  linarith only [fixed]


private def touched (z : Fin h → Fin n) : Finset (Fin n) :=
  univ.image z ∪ univ.image (T ∘ z)

private lemma touched_cons (D : Finset (Fin n)) (x : Fin n) (z : Fin h → Fin n) :
    D ∪ touched T (Fin.cons x z) = insert x (insert (T x) D) ∪ touched T z := by
  ext y
  simp only [touched,mem_union,mem_insert,mem_image,mem_univ,true_and,Fin.exists_fin_succ,
    Fin.cons_zero,Fin.cons_succ,Function.comp_apply]
  grind

private lemma lists (hn : 1 ≤ n)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ))
    (h : ℕ) (D : Finset (Fin n)) (room : D.card + 2*h ≤ 4*q) :
    (∑ z : Fin h → Fin n, weight T (D ∪ touched T z)) ≤
      weight T D * (8*(q:ℝ)+2)^h := by
  induction h generalizing D with
  | zero =>
    have empty (z : Fin 0 → Fin n) : touched T z = ∅ := by ext i; simp [touched]
    simp only [empty,union_empty,Fintype.sum_unique,pow_zero,mul_one,le_refl]
  | succ h ih =>
    let U (x : Fin n) := insert x (insert (T x) D)
    have more : (∑ x, weight T (U x)) ≤ weight T D * (8*(q:ℝ)+2) := by
      refine (step T hn hfix D).trans (mul_le_mul_of_nonneg_left ?_ (weight_nn T D))
      have dc : (D.card:ℝ) ≤ 4*q := by exact_mod_cast (show D.card ≤ 4*q by omega)
      linarith only [dc]
    rw [Tails.sum_cons]
    calc
      _ ≤ ∑ x, weight T (U x) * (8*(q:ℝ)+2)^h := by
        refine sum_le_sum fun x _ => ?_
        simp_rw [touched_cons]
        refine ih (U x) ?_
        have a := card_insert_le (T x) D
        have b := card_insert_le x (insert (T x) D)
        unfold U
        omega
      _ ≤ _ := by
        rw [← sum_mul,pow_succ' (8*(q:ℝ)+2),← mul_assoc]
        exact mul_le_mul_of_nonneg_right more (by positivity)

private lemma tuples (hn : 1 ≤ n)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ))
    (D : Finset (Fin n)) (room : D.card ≤ 2*q) :
    (∑ z : Tuples n q, weight T (D ∪ arrowLabels T z)) ≤
      weight T D * (8*(q:ℝ)+2)^q :=
  (Tails.sum_embedded (f:=fun z : Fin q → Fin n => weight T (D ∪ touched T z))
    (fun _ => weight_nn T _)).trans (lists T hn hfix q D (by omega))

theorem weighted (hn : 1 ≤ n)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      weight T (arrowLabels T z ∪ arrowLabels T z')) ≤ (8*(q:ℝ)+2)^(2*q) := by
  have a := tuples T (q:=q) hn hfix ∅ (by simp)
  have empty : weight T ∅ = 1 := by simp [weight,cost,loops]
  simp only [empty_union,empty,one_mul] at a
  refine (sum_le_sum (fun z _ =>
    tuples T hn hfix (arrowLabels T z) (arrowLabels_card T z).2)).trans ?_
  rw [← sum_mul,two_mul q,pow_add]
  exact mul_le_mul_of_nonneg_right a (by positivity)

/-- A common source has to be a non-loop. Count it at most twice. -/
theorem fresh_card (z z' : Tuples n q)
    (fresh : ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x) :
    let D := arrowLabels T z ∪ arrowLabels T z'
    2*q + (loops T D).card ≤ 2*D.card := by
  intro D
  have sub : univ.image z ∪ univ.image z' ⊆ D := union_subset_union
    subset_union_left subset_union_left
  have sub' : univ.image z ∩ univ.image z' ⊆ D.filter (fun x => ¬ T x = x) := by
    intro x hx
    exact mem_filter.mpr ⟨sub (mem_union_left _ (mem_inter.mp hx).1),fresh x hx⟩
  have a := card_le_card sub
  have b := card_le_card sub'
  have c := card_filter_add_card_filter_not (s:=D) (fun x => T x = x)
  have e := card_union_add_card_inter (univ.image z) (univ.image z')
  rw [card_image_of_injective _ z.injective,card_image_of_injective _ z'.injective,
    card_univ,Fintype.card_fin] at e
  unfold loops
  omega

/-- The finite size conditions used for the fourth moment. -/
structure Scale (n p q : ℕ) : Prop where
  hn : 1 ≤ n
  large : 10 ≤ (n:ℝ)^(1/100:ℝ)
  prefixSize : (p:ℝ) ≤ 2 * (n:ℝ)^(87/10000:ℝ)
  length : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)

lemma slot_bound (size : Scale n p q) (hh : h ≤ 4*q) :
    (n:ℝ)^h / 2 ≤ slots (n-p) h := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr size.hn
  have np := zero_lt_one.trans_le one
  let x := (n:ℝ)^(87/10000:ℝ)
  have hx : 1 ≤ x := one_le_rpow one (by norm_num)
  have hl : (h:ℝ) ≤ 4 * x := by
    have : (h:ℝ) ≤ 4*q := by exact_mod_cast hh
    linarith only [this,size.length]
  have hp : (p:ℝ) ≤ 2 * x := size.prefixSize
  have big : (100:ℝ) * x ^ 2 ≤ n := by
    refine (mul_le_mul_of_nonneg_right (show (100:ℝ) ≤ ((n:ℝ)^(1/100:ℝ))^2 by
      nlinarith only [size.large, sq_nonneg ((n:ℝ)^(1/100:ℝ)-10)]) (sq_nonneg x)).trans ?_
    unfold x
    rw [sq,sq,← rpow_add np,← rpow_add np,← rpow_add np]
    exact rpow_le_self_of_one_le one (by norm_num)
  have width : 6*x ≤ (n:ℝ) := by nlinarith
  have keep : 12*(h:ℝ)*x ≤ n := by nlinarith only [big,hx,hl,sq_nonneg x]

  let v := ((n:ℝ)-6*x)/n
  have vpos : 0 ≤ v := div_nonneg (sub_nonneg.mpr width) np.le
  have loss : (h:ℝ)*(1-v) ≤ 1/2 := by
    have eq : 1-v = 6*x/n := by unfold v; field_simp; ring
    rw [eq,← mul_div_assoc,div_le_iff₀ np]
    linarith only [keep]
  have bern := one_add_mul_le_pow (show -2 ≤ v-1 by linarith only [vpos]) h
  rw [add_sub_cancel] at bern
  have half : (1:ℝ)/2 ≤ v^h := by linarith only [bern,loss]
  unfold v at half
  rw [div_pow,le_div_iff₀ (by positivity),one_div,inv_mul_eq_div] at half
  have low : (n:ℝ)-6*x ≤ ((n-p+1-h:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    have hn : n ≤ (n-p+1-h)+(p+h) := by omega
    have hn' : (n:ℝ) ≤ ↑(n-p+1-h) + ((p:ℝ)+h) := by exact_mod_cast hn
    linarith only [hn',hp,hl]
  refine half.trans ((pow_le_pow_left₀ (sub_nonneg.mpr width) low h).trans ?_)
  unfold slots
  exact_mod_cast Nat.pow_sub_le_descFactorial (n-p) h


lemma exposure_size (size : Scale n p q) :
    8*(q:ℝ)+2 ≤ (n:ℝ)^(187/10000:ℝ) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr size.hn
  have hx : 1 ≤ (n:ℝ)^(87/10000:ℝ) := one_le_rpow (Nat.one_le_cast.mpr size.hn) (by norm_num)
  have bound := mul_le_mul_of_nonneg_right size.large (zero_le_one.trans hx)
  rw [← rpow_add np, show (1/100 + 87/10000:ℝ) = 187/10000 by norm_num] at bound
  linarith only [size.length,bound,hx]

def price (p : ℕ) (z z' : Tuples n q) :=
  let m := (arrowLabels T z ∪ arrowLabels T z').card
  (m.factorial : ℝ) / slots (n-p) m

lemma factor (size : Scale n p q) (z z' : Tuples n q)
    (fresh : ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x) :
    price T p z z' ≤ 2 * (n:ℝ)^(-(48/100:ℝ)*q) *
      weight T (arrowLabels T z ∪ arrowLabels T z') := by
  let D := arrowLabels T z ∪ arrowLabels T z'
  let m := D.card
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr size.hn
  have hi : m ≤ 4*q := (arrow_pair_card T z z').2
  have hm : (m:ℝ) ≤ 4*q := by exact_mod_cast hi
  have base : (m:ℝ) ≤ (n:ℝ)^(187/10000:ℝ) := by
    linarith only [hm,exposure_size size,Nat.cast_nonneg (α:=ℝ) q]
  have fact : (m.factorial:ℝ) ≤ ((n:ℝ)^(187/10000:ℝ))^m :=
    le_trans (by exact_mod_cast Nat.factorial_le_pow m : (m.factorial:ℝ) ≤ (m:ℝ)^m)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) base m)
  have den := slot_bound size hi
  have ef : 2*(q:ℝ) + (loops T D).card ≤ 2*(m:ℝ) := by exact_mod_cast fresh_card T z z' fresh
  calc
    _ ≤ (m.factorial:ℝ) / ((n:ℝ)^m / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) den
    _ ≤ ((n:ℝ)^(187/10000:ℝ))^m / ((n:ℝ)^m / 2) :=
      div_le_div_of_nonneg_right fact (by positivity)
    _ = 2 * ((n:ℝ)^(187/10000:ℝ))^m * (n:ℝ)^(-(m:ℝ)) := by
      rw [Real.rpow_neg np.le,Real.rpow_natCast,div_div_eq_mul_div]
      ring
    _ ≤ 2 * (n:ℝ)^(-(48/100:ℝ)*q) * weight T D := by
      unfold weight
      rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),← rpow_mul_natCast np.le,
        ← rpow_add np,← rpow_add np]
      refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
        (Nat.one_le_cast.mpr size.hn) ?_) (by norm_num)
      change _ ≤ _ + (-(m:ℝ)/2 - (177/1000:ℝ)*(loops T D).card)
      linarith only [ef,Nat.cast_nonneg (α:=ℝ) (loops T D).card,Nat.cast_nonneg (α:=ℝ) m]

open scoped Classical in
/-- Summing the signed-product prices of the remaining two tuples. -/
theorem sum_price (size : Scale n p q)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      if ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x then price T p z z' else 0) ≤
      (n:ℝ)^(-(43/100:ℝ)*q) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr size.hn
  have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr size.hn
  by_cases hq : q = 0
  · subst q
    have empty (z : Tuples n 0) : arrowLabels T z = ∅ := by simp [arrowLabels]
    simp [price,empty,slots]
  have point (z z' : Tuples n q) :
      (if ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x then price T p z z' else 0) ≤
        2 * (n:ℝ)^(-(48/100:ℝ)*q) * weight T (arrowLabels T z ∪ arrowLabels T z') := by
    split
    · exact factor T size _ _ (by assumption)
    · exact mul_nonneg (by positivity) (weight_nn T _)
  refine (sum_le_sum fun z _ => sum_le_sum fun z' _ => point z z').trans ?_
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (weighted T size.hn hfix) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (exposure_size size) (2*q)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 2 ≤ (n:ℝ)^(1/100:ℝ) by linarith only [size.large])
      (by positivity)) (by positivity)).trans ?_
  rw [← rpow_add np,← rpow_mul_natCast np.le,← rpow_add np]
  apply rpow_le_rpow_of_exponent_le one
  push_cast
  linarith only [show (1:ℝ) ≤ q by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq]

end Six.MomentArrow
end
