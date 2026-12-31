import Formation.Step01

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/MomentWideArrow.lean -/
/-!
# Two weights for the longer promotion range

Paper lines 1066–1086, 2502–2505 and 3230. Each moving endpoint carries
n^(-.487795) and each fixed endpoint n^(-.52059). The cost of exposing
one arrow is at most 8d + 2 n^.01621. This replaces the enumeration of
labelled path and cycle patterns.
-/
noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading
open Six.MomentArrow (loops fresh_card)
namespace Six.MomentWideArrow

variable {n q h p : ℕ} (T : Equiv.Perm (Fin n))



def cost (D : Finset (Fin n)) : ℝ :=
  -(487795/1000000 : ℝ) * (D.card : ℝ) - (32795/1000000 : ℝ) * (loops T D).card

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
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (545/1000:ℝ))
    (D : Finset (Fin n)) :
    (∑ x, weight T (insert x (insert (T x) D))) ≤ weight T D * (2 * D.card + 2*(n:ℝ)^(2441/100000:ℝ)) := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  let U (x : Fin n) := insert x (insert (T x) D)
  let b (x : Fin n) := (n:ℝ) ^ (cost T (U x) - cost T D)
  let w := (n:ℝ) ^ (-(52059/100000:ℝ))
  have point (x : Fin n) :
      b x ≤ bit (x ∈ D) + bit (T x ∈ D) + w * bit (T x = x) + (n:ℝ)^(-(97559/100000:ℝ)) := by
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
      refine (bound (-(52059/100000:ℝ)) ?_).trans (le_add_of_nonneg_right (by positivity))
      have eq : U x = insert x D := by simp [U, he]
      have hf : loops T (U x) = insert x (loops T D) := by
        simp [eq,loops,filter_insert,he]
      have hm : x ∉ loops T D := fun h => hx (mem_filter.mp h).1
      unfold cost
      rw [hf,eq,card_insert_of_notMem hm,card_insert_of_notMem hx]
      push_cast
      linarith
    have hf : x ∉ insert (T x) D := by simp [hx, Ne.symm he]
    refine (bound (-(97559/100000:ℝ)) ?_).trans (le_add_of_nonneg_left hlo)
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
  have fixed : w * ((loops T univ).card:ℝ) ≤ (n:ℝ)^(2441/100000:ℝ) := by
    unfold w
    refine (mul_le_mul_of_nonneg_left hfix (by positivity)).trans_eq ?_
    rw [← rpow_add np]; congr 1; norm_num
  change (∑ x, weight T (U x)) ≤ _
  simp_rw [split]
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => point x).trans ?_) (weight_nn T D)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    Equiv.sum_comp T (fun x => bit (x ∈ D)),old,← mul_sum,bit_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm (n:ℝ),← rpow_add_one np.ne',
    show -(97559/100000:ℝ) + 1 = 2441/100000 by norm_num]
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
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (545/1000:ℝ))
    (h : ℕ) (D : Finset (Fin n)) (room : D.card + 2*h ≤ 4*q) :
    (∑ z : Fin h → Fin n, weight T (D ∪ touched T z)) ≤
      weight T D * (8*(q:ℝ)+2*(n:ℝ)^(2441/100000:ℝ))^h := by
  induction h generalizing D with
  | zero =>
    have empty (z : Fin 0 → Fin n) : touched T z = ∅ := by ext i; simp [touched]
    simp only [empty,union_empty,Fintype.sum_unique,pow_zero,mul_one,le_refl]
  | succ h ih =>
    let U (x : Fin n) := insert x (insert (T x) D)
    have more : (∑ x, weight T (U x)) ≤ weight T D * (8*(q:ℝ)+2*(n:ℝ)^(2441/100000:ℝ)) := by
      refine (step T hn hfix D).trans (mul_le_mul_of_nonneg_left ?_ (weight_nn T D))
      have dc : (D.card:ℝ) ≤ 4*q := by exact_mod_cast (show D.card ≤ 4*q by omega)
      linarith only [dc]
    rw [Tails.sum_cons]
    calc
      _ ≤ ∑ x, weight T (U x) * (8*(q:ℝ)+2*(n:ℝ)^(2441/100000:ℝ))^h := by
        refine sum_le_sum fun x _ => ?_
        simp_rw [touched_cons]
        refine ih (U x) ?_
        have a := card_insert_le (T x) D
        have b := card_insert_le x (insert (T x) D)
        unfold U
        omega
      _ ≤ _ := by
        rw [← sum_mul,pow_succ' (8*(q:ℝ)+2*(n:ℝ)^(2441/100000:ℝ)),← mul_assoc]
        exact mul_le_mul_of_nonneg_right more (by positivity)

private lemma tuples (hn : 1 ≤ n)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (545/1000:ℝ))
    (D : Finset (Fin n)) (room : D.card ≤ 2*q) :
    (∑ z : Tuples n q, weight T (D ∪ arrowLabels T z)) ≤
      weight T D * (8*(q:ℝ)+2*(n:ℝ)^(2441/100000:ℝ))^q :=
  (Tails.sum_embedded (f:=fun z : Fin q → Fin n => weight T (D ∪ touched T z))
    (fun _ => weight_nn T _)).trans (lists T hn hfix q D (by omega))

theorem weighted (hn : 1 ≤ n)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (545/1000:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      weight T (arrowLabels T z ∪ arrowLabels T z')) ≤ (8*(q:ℝ)+2*(n:ℝ)^(2441/100000:ℝ))^(2*q) := by
  have a := tuples T (q:=q) hn hfix ∅ (by simp)
  have empty : weight T ∅ = 1 := by simp [weight,cost,loops]
  simp only [empty_union,empty,one_mul] at a
  refine (sum_le_sum (fun z _ =>
    tuples T hn hfix (arrowLabels T z) (arrowLabels_card T z).2)).trans ?_
  rw [← sum_mul,two_mul q,pow_add]
  exact mul_le_mul_of_nonneg_right a (by positivity)

/-- The finite size conditions used for the fourth moment. -/
structure Scale (n p q : ℕ) : Prop where
  hn : 1 ≤ n
  large : 10 ≤ (n:ℝ)^(1/100000:ℝ)
  prefixSize : (p:ℝ) ≤ 2 * (n:ℝ)^(244/10000:ℝ)
  length : (q:ℝ) ≤ (n:ℝ)^(244/10000:ℝ)

lemma slot_bound (size : Scale n p q) (hh : h ≤ 4*q) :
    (n:ℝ)^h / 2 ≤ slots (n-p) h := by
  have one : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr size.hn
  have np := zero_lt_one.trans_le one
  let x := (n:ℝ)^(244/10000:ℝ)
  have hx : 1 ≤ x := one_le_rpow one (by norm_num)
  have hl : (h:ℝ) ≤ 4 * x := by
    have : (h:ℝ) ≤ 4*q := by exact_mod_cast hh
    exact this.trans (mul_le_mul_of_nonneg_left size.length (by norm_num))
  have hp : (p:ℝ) ≤ 2 * x := size.prefixSize
  have big : (100:ℝ) * x ^ 2 ≤ n := by
    refine (mul_le_mul_of_nonneg_right (show (100:ℝ) ≤ ((n:ℝ)^(1/100000:ℝ))^2 by
      nlinarith only [size.large, sq_nonneg ((n:ℝ)^(1/100000:ℝ)-10)]) (sq_nonneg x)).trans ?_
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





/-- A source which is also a target cannot be deleted by harmonicity. -/
def blocked (z z' : Tuples n q) :=
  (univ.image z ∪ univ.image z') ∩ (univ.image (T • z) ∪ univ.image (T • z'))

theorem block_card (z z' : Tuples n q)
    (fresh : ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x) :
    let D := arrowLabels T z ∪ arrowLabels T z'
    D.card - (blocked T z z').card + (2*q + (loops T D).card) ≤ 2*D.card := by
  intro D
  let S := univ.image z ∪ univ.image z'
  let U := univ.image (T • z) ∪ univ.image (T • z')
  have u : U = S.image T := by
    unfold S U
    rw [image_union,image_image,image_image]
    rfl
  have uc : U.card = S.card := by rw [u,card_image_of_injective _ T.injective]
  have all : D = S ∪ U := by
    unfold D arrowLabels S U
    ext x
    simp only [mem_union]
    tauto
  have b : (blocked T z z').card + D.card = S.card + U.card := by
    rw [all,add_comm]
    exact card_union_add_card_inter S U
  have sub : loops T D ⊆ S.filter (fun x => T x = x) := by
    intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨?_,hf⟩
    rw [all,u] at hx
    rcases mem_union.mp hx with h|h
    · exact h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    rwa [T.injective (e.trans hf.symm)] at hy
  have d : univ.image z ∩ univ.image z' ⊆ S.filter (fun x => ¬ T x = x) := by
    intro x hx
    exact mem_filter.mpr ⟨mem_union_left _ (mem_inter.mp hx).1,fresh x hx⟩
  have t := card_le_card sub
  have t' := card_le_card d
  have c := card_filter_add_card_filter_not (s:=S) (fun x => T x = x)
  have e : S.card + (univ.image z ∩ univ.image z').card = q+q := by
    unfold S
    rw [card_union_add_card_inter,card_image_of_injective _ z.injective,
      card_image_of_injective _ z'.injective,card_univ,Fintype.card_fin]
  have le : S.card ≤ D.card := card_le_card (all ▸ subset_union_left)
  omega

def loss (z z' : Tuples n q) :=
  let m := (arrowLabels T z ∪ arrowLabels T z').card
  (4*(q:ℝ)+1)^(m-(blocked T z z').card)

def price (p : ℕ) (z z' : Tuples n q) :=
  let m := (arrowLabels T z ∪ arrowLabels T z').card
  loss T z z' / slots (n-p) m

lemma exposure_size (size : Scale n p q) :
    8*(q:ℝ)+2*(n:ℝ)^(2441/100000:ℝ) ≤ (n:ℝ)^(2442/100000:ℝ) ∧
    4*(q:ℝ)+1 ≤ (n:ℝ)^(2441/100000:ℝ) := by
  have one := Nat.one_le_cast (α:=ℝ) |>.mpr size.hn
  have np := zero_lt_one.trans_le one
  have hx : 1 ≤ (n:ℝ)^(244/10000:ℝ) := one_le_rpow one (by norm_num)
  have h1 := mul_le_mul_of_nonneg_right size.large (zero_le_one.trans hx)
  have h2 := mul_le_mul_of_nonneg_right size.large
    (show 0 ≤ (n:ℝ)^(2441/100000:ℝ) by positivity)
  rw [← rpow_add np,show (1/100000+244/10000:ℝ) = 2441/100000 by norm_num] at h1
  rw [← rpow_add np,show (1/100000+2441/100000:ℝ) = 2442/100000 by norm_num] at h2
  constructor <;> linarith only [size.length,h1,h2,hx]

lemma factor (size : Scale n p q) (z z' : Tuples n q)
    (fresh : ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x) :
    price T p z z' ≤ 2 * (n:ℝ)^(-(5122/10000:ℝ)*q) *
      weight T (arrowLabels T z ∪ arrowLabels T z') := by
  let D := arrowLabels T z ∪ arrowLabels T z'
  let m := D.card
  let a := m - (blocked T z z').card
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr size.hn
  have hi : m ≤ 4*q := (arrow_pair_card T z z').2
  have fact : loss T z z' ≤ ((n:ℝ)^(2441/100000:ℝ))^a :=
    pow_le_pow_left₀ (by positivity) (exposure_size size).2 a
  have den := slot_bound size hi
  have ef : (a:ℝ) + (2*(q:ℝ) + (loops T D).card) ≤ 2*(m:ℝ) := by
    exact_mod_cast block_card T z z' fresh
  calc
    _ ≤ loss T z z' / ((n:ℝ)^m / 2) :=
      div_le_div_of_nonneg_left (by unfold loss; positivity) (by positivity) den
    _ ≤ ((n:ℝ)^(2441/100000:ℝ))^a / ((n:ℝ)^m / 2) :=
      div_le_div_of_nonneg_right fact (by positivity)
    _ = 2 * ((n:ℝ)^(2441/100000:ℝ))^a * (n:ℝ)^(-(m:ℝ)) := by
      rw [Real.rpow_neg np.le,Real.rpow_natCast,div_div_eq_mul_div]
      ring
    _ ≤ 2 * (n:ℝ)^(-(5122/10000:ℝ)*q) * weight T D := by
      unfold weight
      rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),← rpow_mul_natCast np.le,
        ← rpow_add np,← rpow_add np]
      refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
        (Nat.one_le_cast.mpr size.hn) ?_) (by norm_num)
      change _ ≤ _ + (-(487795/1000000:ℝ)*(m:ℝ) - (32795/1000000:ℝ)*(loops T D).card)
      linarith only [ef,Nat.cast_nonneg (α:=ℝ) (loops T D).card,
        Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) a]
open scoped Classical in
/-- Summing the refined signed-product prices of the remaining two tuples. -/
theorem sum_price (size : Scale n p q)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (545/1000:ℝ)) :
    (∑ z : Tuples n q, ∑ z' : Tuples n q,
      if ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x then price T p z z' else 0) ≤
      (n:ℝ)^(-(4546/10000:ℝ)*q) := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr size.hn
  have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr size.hn
  by_cases hq : q = 0
  · subst q
    have empty (z : Tuples n 0) : arrowLabels T z = ∅ := by simp [arrowLabels]
    simp [price,empty,slots,loss]
  have point (z z' : Tuples n q) :
      (if ∀ x ∈ univ.image z ∩ univ.image z', T x ≠ x then price T p z z' else 0) ≤
        2 * (n:ℝ)^(-(5122/10000:ℝ)*q) * weight T (arrowLabels T z ∪ arrowLabels T z') := by
    split
    · exact factor T size _ _ (by assumption)
    · exact mul_nonneg (by positivity) (weight_nn T _)
  refine (sum_le_sum fun z _ => sum_le_sum fun z' _ => point z z').trans ?_
  simp_rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (weighted T size.hn hfix) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (exposure_size size).1 (2*q)) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show 2 ≤ (n:ℝ)^(1/100000:ℝ) by linarith only [size.large])
      (by positivity)) (by positivity)).trans ?_
  rw [← rpow_add np,← rpow_mul_natCast np.le,← rpow_add np]
  apply rpow_le_rpow_of_exponent_le one
  push_cast
  linarith only [show (1:ℝ) ≤ q by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq]

end Six.MomentWideArrow
end
end

section
/- Six/MomentWideMixed.lean -/
/-!
# The two sections in the signed fourth moment

Paper, lines 1066–1086, 2502 and 3230. This adapts the numbering of arrow endpoints from
Reduction.ReadArrowSigned and the conditional averaging of
Reduction.ReadArrowPair. Different placements give different functions,
and the bound must retain the product of their squared norms.
-/

noncomputable section
open Finset Babai Babai.Alt Babai.Alt.Reading Babai.Alt.Reading.Arrow
open Six.MomentWideArrow (blocked loss)
namespace Six.MomentWideMixed

variable {n k p q : ℕ} {C : Finset (A n)} {ν : Law C}
  {P : Tuples n p} {u w : Tuples n q → ℝ}

/-- Factor the four evaluations through the tuple of distinct arrow
endpoints. The signed sum pays once per possible singleton among
the number of endpoints, even if some of the four tuples coincide. -/
theorem signed (T : Equiv.Perm (Fin n)) (z z' : Tuples n q)
    (hu : Harmonic u) (hw : Harmonic w) (off : Avoids P u) (offw : Avoids P w) :
    let m := (arrowLabels T z ∪ arrowLabels T z').card
    ∃ (X : Tuples n m) (f : Tuples n m → ℝ),
      |∑ x, f x| ≤ (loss T z z') * (energy u * energy w) ∧ Avoids P f ∧
      ∀ v : A n, f (v • X) =
        u (v • z) * u (v • (T • z)) * (w (v • z') * w (v • (T • z'))) := by
  let U := arrowLabels T z ∪ arrowLabels T z'
  let Z (j : Bool × Bool) : Tuples n q :=
    if j.1 then (if j.2 then z else T • z) else (if j.2 then z' else T • z')
  have mem (j : Bool × Bool) (k : Fin q) : Z j k ∈ U := by
    rcases j with ⟨a,b⟩
    cases a <;> cases b
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
  have all (x : Fin n) (hx : x ∈ U) : ∃ j k, Z j k = x := by
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨k,_,hk⟩ := mem_image.mp h
        exact ⟨(true,true),k,hk⟩
      obtain ⟨k,_,hk⟩ := mem_image.mp h
      exact ⟨(true,false),k,hk⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨k,_,hk⟩ := mem_image.mp h
      exact ⟨(false,true),k,hk⟩
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    exact ⟨(false,false),k,hk⟩
  let e := U.equivFin.symm
  let X : Tuples n U.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  let E (j : Bool × Bool) : Tuples U.card q :=
    ⟨fun k => e.symm ⟨Z j k,mem j k⟩,
      fun _ _ h => (Z j).injective (congrArg Subtype.val (e.symm.injective h))⟩
  have base (j : Bool × Bool) (k : Fin q) : X (E j k) = Z j k :=
    congrArg Subtype.val (e.apply_symm_apply ⟨Z j k,mem j k⟩)
  let a := fun j k => E j k
  have cov : Incidence.covers a := by
    intro i
    obtain ⟨j,k,hk⟩ := all (X i) (e i).property
    exact ⟨j,(Incidence.mem_letters _ _ _).mpr ⟨k,X.injective ((base j k).trans hk)⟩⟩
  let W (j : Bool × Bool) := if j.1 then u else w
  have harm (j) : Harmonic (W j) := by unfold W; split <;> assumption
  have avoid (j) : Avoids P (W j) := by unfold W; split <;> assumption
  let f (x : Tuples n U.card) := ∏ j, W j (face (E j) x)
  refine ⟨X,f,?_,?_,?_⟩
  · have eq (x : Tuples n U.card) : f x = ∏ j, padded (W j) (x ∘ a j) := by
      unfold f
      apply prod_congr rfl
      intro j _
      exact (padded_at (W j) (face (E j) x)).symm
    simp_rw [eq]
    let G := blocked T z z'
    have sub : G ⊆ U := by
      intro x hx
      rcases mem_union.mp (mem_inter.mp hx).1 with l|r
      · exact mem_union_left _ (mem_union_left _ l)
      · exact mem_union_right _ (mem_union_left _ r)
    let good : ↥G ↪ Fin U.card := (⟨
      (fun t : ↥G => (⟨t.val,sub t.property⟩ : ↥U)),
      (fun _ _ h => Subtype.ext (congrArg (fun t : ↥U => t.val) h))⟩ : ↥G ↪ ↥U).trans e.symm.toEmbedding
    have gx (t : ↥G) : X (good t) = t.val :=
      congrArg Subtype.val (e.apply_symm_apply ⟨t.val,sub t.property⟩)
    have covered (t : ↥G) : MomentRefine.Double a (good t) := by
      obtain ⟨src,tgt⟩ := mem_inter.mp t.property
      have left : ∃ b, t.val ∈ univ.image (Z (b,true)) := by
        rcases mem_union.mp src with l|r
        · exact ⟨true,l⟩
        · exact ⟨false,r⟩
      have right : ∃ b, t.val ∈ univ.image (Z (b,false)) := by
        rcases mem_union.mp tgt with l|r
        · exact ⟨true,l⟩
        · exact ⟨false,r⟩
      obtain ⟨b,hb⟩ := left
      obtain ⟨c,hc⟩ := right
      have atT (j) (hj : t.val ∈ univ.image (Z j)) : good t ∈ Incidence.letters a j := by
        obtain ⟨i,_,hi⟩ := mem_image.mp hj
        exact (Incidence.mem_letters _ _ _).mpr
          ⟨i,X.injective ((base j i).trans (hi.trans (gx t).symm))⟩
      exact ⟨(b,true),(c,false),by simp,atT _ hb,atT _ hc⟩
    have size : (Fintype.card (Fin U.card) : ℝ) ≤ 4*(q:ℝ)+1 := by
      rw [Fintype.card_fin]
      have le : (U.card:ℝ) ≤ 4*q := by exact_mod_cast (arrow_pair_card T z z').2
      linarith only [le]
    have bound := MomentRefine.signed a W harm cov good covered (by simp) size
    rw [Fintype.card_coe] at bound
    rw [Fintype.prod_prod_type] at bound
    simp only [Fintype.card_fin, Fintype.prod_bool, W, Bool.false_eq_true,
      ite_false, ite_true, Real.mul_self_sqrt (energy_nonneg _)] at bound
    exact bound
  · intro x hx i l
    obtain ⟨j,hj⟩ := cov l
    obtain ⟨k,hk⟩ := (Incidence.mem_letters _ _ _).mp hj
    have nz : W j (face (E j) x) ≠ 0 := by
      intro bad
      exact hx (prod_eq_zero (mem_univ j) bad)
    rw [← hk]
    exact avoid j _ nz i k
  · intro v
    have move (j : Bool × Bool) : face (E j) (v • X) = v • Z j :=
      congrArg (fun y : Tuples n q => v • y)
        (show face (E j) X = Z j from Function.Embedding.ext (base j))
    unfold f W
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool,move]
    rfl

/-- Lemma 10.2, multiplied by the probability of the prescribed prefix. -/
theorem factorial_bound (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u) (hw : Harmonic w) (off : Avoids P u) (offw : Avoids P w)
    (T : Equiv.Perm (Fin n)) (z z' : Tuples n q) :
    let m := (arrowLabels T z ∪ arrowLabels T z').card
    |ν.mean (fun v => bit (v • R = P) *
      (u (v • z) * u (v • (T • z)) * (w (v • z') * w (v • (T • z')))))| ≤
      ν.prob (fun v => v • R = P) * ((loss T z z') / slots (n-p) m) * (energy u * energy w) := by
  obtain ⟨X,f,small,avoids,act⟩ := Six.MomentWideMixed.signed T z z' hu hw off offw
  have fit := (Nat.add_le_add_left (arrow_pair_card T z z').2 p).trans room
  have bound := uniform exacts big P R X f avoids fit
  simp_rw [act] at bound
  intro m
  rw [mul_assoc (ν.prob _), ← mul_div_right_comm]
  exact bound.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right small (by unfold slots; positivity)) (ν.prob_nonneg _))

open Six.MomentSection Six.MomentPlacement

variable {d : ℕ} {U : Finset (Fin n)}

/-- Restriction avoids the entire enlarged prefix, including the assigned U-letters. -/
theorem avoids_prefix (e : (↥U ⊕ Fin d) ≃ Fin q)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U) : Avoids P (restrict e u) := by
  intro w hw i j eq
  have hu : P i ∈ U := by
    obtain ⟨y, hy, rfl, hn⟩ := restrict_support e u w hw
    exact (off y hn i (e (.inr j))).resolve_left (fun h => h eq)
  exact avoids_restrict e u ∅ (fun _ _ _ => notMem_empty _) w hw j
    (mem_union_right _ (eq ▸ hu))

/-- A single enlarged prefix prescription fixes the image of each common
fixed letter, with possibly different placements in the two tuples.
The factorial now involves only labels in the free coordinates. -/
theorem section_bound (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*d ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U)
    (T : Equiv.Perm (Fin n)) (z z' : Tuples n q)
    (e e' : (↥U ⊕ Fin d) ≃ Fin q) (ι : ↥U ↪ Fin p)
    (hP : ∀ x, P (ι x) = x.val)
    (hR : ∀ x, z (e (.inl x)) = R (ι x))
    (hR' : ∀ x, z' (e' (.inl x)) = R (ι x))
    (hT : ∀ x, T (R (ι x)) = R (ι x)) :
    let m := (arrowLabels T (project e z) ∪ arrowLabels T (project e' z')).card
    |ν.mean (fun v => bit (v • R = P) *
      (u (v • z) * u (v • (T • z)) * (u (v • z') * u (v • (T • z')))))| ≤
      ν.prob (fun v => v • R = P) * ((loss T (project e z) (project e' z')) / slots (n-p) m) *
        (a u U (placement e) * a u U (placement e')) := by
  have bd := Six.MomentWideMixed.factorial_bound exacts big room P R
    (harmonic_restrict e u hu) (harmonic_restrict e' u hu)
    (avoids_prefix e off) (avoids_prefix e' off) T (project e z) (project e' z')
  have eng (t : (↥U ⊕ Fin d) ≃ Fin q) :
      energy (restrict t u) = a u U (placement t) := energy_restrict t u
  rw [eng, eng] at bd
  intro m
  refine le_trans (le_of_eq (congrArg abs ?_)) bd
  apply ν.congr
  intro v _
  by_cases hv : v • R = P
  · have eval (t : (↥U ⊕ Fin d) ≃ Fin q) (y : Tuples n q)
        (hy : ∀ x, y (t (.inl x)) = R (ι x)) :
        u (v • y) = restrict t u (v • project t y) := by
      refine (restrict_eval t u (v • y) ?_).symm
      intro x
      change v.val (y (t (.inl x))) = x.val
      rw [hy]
      exact (DFunLike.congr_fun hv (ι x)).trans (hP x)
    have move (t : (↥U ⊕ Fin d) ≃ Fin q) (y : Tuples n q)
        (hy : ∀ x, y (t (.inl x)) = R (ι x)) :
        ∀ x, (T • y) (t (.inl x)) = R (ι x) := by
      intro x
      change T (y (t (.inl x))) = R (ι x)
      rw [hy, hT]
    rw [eval e z hR, eval e' z' hR', eval e _ (move e z hR), eval e' _ (move e' z' hR')]
    rfl
  · rw [bit_no hv, zero_mul, zero_mul]

end Six.MomentWideMixed
end
end

section
/- Six/MomentSigned.lean -/
/-!
Mixed signed incidence sums for paper.tex, lines 408–417. We adapt the
double-cover argument of Reduction.ReadPlainHolder and singleton elimination
of Reduction.ReadPlainSigned to one function for each incidence map.
The square root factors are kept throughout, including when a section is zero.
-/

noncomputable section
open Real Finset Classical Babai Babai.Alt
namespace Six.MomentSigned

variable {I J G X Y : Type}

/-- Sum over one coordinate. Use the square sums for two factors,
and the pointwise bounds for all the others. -/
private lemma two_factors (T : Finset X) (D : Finset J)
    (v : X → J → ℝ) (w : J → ℝ)
    (hv : ∀ x j, 0 ≤ v x j) (hw : ∀ j, 0 ≤ w j)
    (le : ∀ x j, v x j ≤ w j)
    {a b : J} (ha : a ∈ D) (hb : b ∈ D) (ne : a ≠ b)
    (A : ∑ x ∈ T, (v x a)^2 ≤ (w a)^2) (B : ∑ x ∈ T, (v x b)^2 ≤ (w b)^2) :
    ∑ x ∈ T, ∏ j ∈ D, v x j ≤ ∏ j ∈ D, w j := by
  have cs : ∑ x ∈ T, v x a * v x b ≤ w a * w b := by
    apply le_of_sq_le_sq _ (mul_nonneg (hw a) (hw b))
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq T (fun x => v x a) (fun x => v x b)).trans
      (mul_le_mul A B (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  let R := (D.erase a).erase b
  have split (f : J → ℝ) :
      ∏ j ∈ D, f j = f a * f b * ∏ j ∈ R, f j := by
    rw [← mul_prod_erase _ f ha, ← mul_prod_erase _ f (mem_erase.mpr ⟨ne.symm,hb⟩),
      ← mul_assoc]
  simp_rw [split]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cs
    (prod_nonneg (s:=R) (fun j _ => hw j)))
  rw [sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j _ => hv x j) (fun j _ => le x j))
    (mul_nonneg (hv x a) (hv x b))

private def size (u : Y → ℝ) (p : G → Y) (S : Finset G) :=
  √(∑ y ∈ S.image p, u y ^ 2)

private lemma size_mono (u : Y → ℝ) (p : G → Y) {S T : Finset G} (h : S ⊆ T) :
    size u p S ≤ size u p T :=
  sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (image_mono p h)
    (fun _ _ _ => sq_nonneg _))

private lemma size_sq (u : Y → ℝ) (p : G → Y) (S : Finset G) :
    size u p S ^ 2 = ∑ y ∈ S.image p, u y ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- An incident projection determines the chosen coordinate. Thus
each of its values contributes to at most one of the square sums. -/
private lemma disjoint_squares (u : Y → ℝ) (p : G → Y) (z : G → X)
    (S : Finset G) (T : Finset X)
    (same : ∀ x ∈ S, ∀ y ∈ S, p x = p y → z x = z y) :
    ∑ t ∈ T, size u p (S.filter fun x => z x = t) ^ 2 ≤ size u p S ^ 2 := by
  let L := fun t => (S.filter fun x => z x = t).image p
  have dis : Set.PairwiseDisjoint (↑T) L := by
    intro s _ t _ ne
    apply disjoint_left.mpr
    intro e hs ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,eq⟩ := mem_image.mp ht
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact ne (ex.symm.trans ((same x hx y hy eq.symm).trans ey))
  have sub : T.biUnion L ⊆ S.image p := by
    intro y hy
    obtain ⟨t,_,e⟩ := mem_biUnion.mp hy
    exact image_mono p (filter_subset (fun x => z x = t) S) e
  simp_rw [size_sq]
  rw [← sum_biUnion dis]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)

/-- Induction on the coordinates which still distinguish the assignments
in S. Each factor pays only for its projected values on the current set. -/
private lemma cover (z : I → G → X) (D : Finset J) (r : J → Finset I)
    (p : J → G → Y) (u : J → Y → ℝ)
    (h : ∀ i, 2 ≤ ∑ j ∈ D, bit (i ∈ r j))
    (L : Finset I) (S : Finset G)
    (inj : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ L, z i x = z i y) → x = y)
    (same : ∀ j ∈ D, ∀ x ∈ S, ∀ y ∈ S, p j x = p j y → ∀ i ∈ r j, z i x = z i y) :
    ∑ x ∈ S, ∏ j ∈ D, |u j (p j x)| ≤ ∏ j ∈ D, size (u j) (p j) S := by
  induction L using Finset.induction_on generalizing S with
  | empty =>
    rcases S.eq_empty_or_nonempty with e | ⟨x,hx⟩
    · rw [e,sum_empty]
      exact prod_nonneg (fun _ _ => sqrt_nonneg _)
    have e : S = {x} := by
      ext y
      exact ⟨fun hy => mem_singleton.mpr (inj y hy x hx (by simp)),
        fun hy => (mem_singleton.mp hy).symm ▸ hx⟩
    simp [e,size,Real.sqrt_sq_eq_abs]
  | @insert i L _ ih =>
    have hits := h i
    rw [bit_sum] at hits
    have many : 1 < (D.filter fun j => i ∈ r j).card := by exact_mod_cast hits
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp many
    obtain ⟨ha,ia⟩ := mem_filter.mp ha
    obtain ⟨hb,ib⟩ := mem_filter.mp hb
    let T := S.image (z i)
    let F (t : X) := S.filter fun x => z i x = t
    have sub (t) : F t ⊆ S := filter_subset _ _
    have step (t) : ∑ x ∈ F t, ∏ j ∈ D, |u j (p j x)| ≤ ∏ j ∈ D, size (u j) (p j) (F t) := by
      refine ih (F t) ?_ (fun j hj x hx y hy => same j hj x (sub t hx) y (sub t hy))
      intro x hx y hy eq
      apply inj x (sub t hx) y (sub t hy)
      intro l hl
      rcases mem_insert.mp hl with rfl | e
      · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      exact eq l e
    have sq (j) (hj : j ∈ D) (ij : i ∈ r j) :
        ∑ t ∈ T, size (u j) (p j) (F t) ^ 2 ≤ size (u j) (p j) S ^ 2 :=
      disjoint_squares (u j) (p j) (z i) S T
        (fun x hx y hy e => same j hj x hx y hy e i ij)
    rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem (z i) hx)
      (fun x => ∏ j ∈ D, |u j (p j x)|)]
    refine (sum_le_sum (s:=T) (fun t _ => step t)).trans ?_
    exact two_factors T D (fun t j => size (u j) (p j) (F t)) (fun j => size (u j) (p j) S)
      (fun _ _ => sqrt_nonneg _) (fun _ => sqrt_nonneg _)
      (fun t j => size_mono (u j) (p j) (sub t)) ha hb ne (sq a ha ia) (sq b hb ib)

open Incidence Deletion

variable {n q : ℕ} [Fintype I] [Fintype J]

private def integrand (a : J → Fin q → I) (u : J → Tuples n q → ℝ) (x : I → Fin n) :=
  ∏ j, padded (u j) (x ∘ a j)

private theorem regular (a : J → Fin q → I) (u : J → Tuples n q → ℝ)
    (h : ∀ i, 2 ≤ ∑ j, bit (i ∈ letters a j)) :
    |∑ x : I ↪ Fin n, integrand a u x| ≤ ∏ j, √(energy (u j)) := by
  let p (j : J) (x : I ↪ Fin n) := x ∘ a j
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [integrand,abs_prod]
  have b := cover (fun i (x : I ↪ Fin n) => x i) univ (letters a) p (fun j => padded (u j))
    h univ univ (fun _ _ _ _ e => Function.Embedding.ext (fun i => e i (mem_univ i)))
    (by
      intro j _ x _ y _ e i hi
      obtain ⟨k,rfl⟩ := (mem_letters a i j).mp hi
      exact congrFun e k)
  refine b.trans (prod_le_prod₀ (fun _ _ => sqrt_nonneg _) ?_)
  intro j _
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ (energy_padded (u j)).le
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [Fintype I] in
private lemma cancel (a : J → Fin q → I) (i : I) (u : J → Tuples n q → ℝ)
    (hu : ∀ j, Harmonic (u j)) {j : J} (hit : i ∈ letters a j)
    (unique : ∀ k, k ≠ j → i ∉ letters a k) (x : Rest i ↪ Fin n) :
    ∑ y, integrand a u (put i x y) = 0 := by
  obtain ⟨k,hk⟩ := (mem_letters _ _ _).mp hit
  have z : ∑ y, padded (u j) (put i x y ∘ a j) = 0 := by
    by_cases inj : Function.Injective (a j)
    · apply (hu j).vary k
      · intro y
        simp [hk]
      intro y t l hl
      have he : a j l ≠ i := by rw [← hk];exact inj.ne hl
      simp [put_other he]
    exact sum_eq_zero fun _ _ => padded_bad _ _
      (fun e => inj (Function.Injective.of_comp e))
  let f (y : Fin n) (l : J) := padded (u l) (put i x y ∘ a l)
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => simp
  | inr h =>
    obtain ⟨d⟩ := h
    have e (y : Fin n) : integrand a u (put i x y) = f y j * ∏ l ∈ univ.erase j, f d l := by
      change ∏ l, f y l = _
      rw [← mul_prod_erase _ (f y) (mem_univ j)]
      congr 1
      apply prod_congr rfl
      intro l hl
      apply congrArg (padded (u l))
      funext t
      have he : a l t ≠ i := fun eq => unique _ (mem_erase.mp hl).1
        ((mem_letters _ _ _).mpr ⟨_,eq⟩)
      simp [put_other he]
    simp_rw [e,← sum_mul]
    rw [show ∑ y, f y j = 0 from z,zero_mul]

private theorem signed_aux (a : J → Fin q → I) (u : J → Tuples n q → ℝ)
    (hu : ∀ j, Harmonic (u j)) (h : Incidence.covers a) :
    |∑ x : I ↪ Fin n, integrand a u x| ≤
      ((Fintype.card I).factorial : ℝ) * ∏ j, √(energy (u j)) := by
  have pos : 0 ≤ ∏ j, √(energy (u j)) := prod_nonneg (fun _ _ => sqrt_nonneg _)
  generalize hd : Fintype.card I = d
  induction d generalizing I with
  | zero =>
    have no := Fintype.card_eq_zero_iff.mp hd
    simpa only [Nat.factorial_zero,Nat.cast_one,one_mul] using
      regular a u (fun i => isEmptyElim i)
  | succ d ih =>
    by_cases good : ∀ i, 2 ≤ ∑ j, bit (i ∈ letters a j)
    · exact (regular a u good).trans
        (le_mul_of_one_le_left pos (Nat.one_le_cast.mpr (Nat.factorial_pos _)))
    obtain ⟨i,j,hit,uniq⟩ := Incidence.singleton a h good
    have sz : Fintype.card (Rest i) = d := by
      unfold Rest
      rw [Fintype.card_subtype_compl (fun x => x = i),hd]
      simp
    rw [Deletion.remove i (integrand a u) (cancel a i u hu hit uniq),abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have part (r : Rest i) (_ : r ∈ univ) :
        |∑ x : Rest i ↪ Fin n, integrand a u (x ∘ put i id r)| ≤
          (d.factorial:ℝ) * ∏ j, √(energy (u j)) :=
      ih (fun j => put i id r ∘ a j) (Incidence.collapse a i h r) sz
    refine (sum_le_sum part).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,sz,Nat.factorial_succ,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)) pos

/-- For a covering pattern of harmonic sections, summing the signed product
over all injections costs at most the factorial of the alphabet size times
the product of the section norms. -/
theorem signed (a : J → Fin q → I) (u : J → Tuples n q → ℝ)
    (hu : ∀ j, Harmonic (u j)) (h : Incidence.covers a) :
    |∑ x : I ↪ Fin n, ∏ j, padded (u j) (x ∘ a j)| ≤
      ((Fintype.card I).factorial : ℝ) * ∏ j, √(energy (u j)) :=
  signed_aux a u hu h

end Six.MomentSigned
end
end

section
/- Six/MomentMixed.lean -/
/-!
# The two sections in the signed fourth moment

Paper, lines 401–422. This adapts the numbering of arrow endpoints from
Reduction.ReadArrowSigned and the conditional averaging of
Reduction.ReadArrowPair. Different placements give different functions,
and the bound must retain the product of their squared norms.
-/

noncomputable section
open Finset Babai Babai.Alt Babai.Alt.Reading Babai.Alt.Reading.Arrow
namespace Six.MomentMixed

variable {n k p q : ℕ} {C : Finset (A n)} {ν : Law C}
  {P : Tuples n p} {u w : Tuples n q → ℝ}

/-- Factor the four evaluations through the tuple of distinct arrow
endpoints. The resulting signed sum costs at most the factorial of
the number of endpoints, even if some of the four tuples coincide. -/
theorem signed (T : Equiv.Perm (Fin n)) (z z' : Tuples n q)
    (hu : Harmonic u) (hw : Harmonic w) (off : Avoids P u) (offw : Avoids P w) :
    let m := (arrowLabels T z ∪ arrowLabels T z').card
    ∃ (X : Tuples n m) (f : Tuples n m → ℝ),
      |∑ x, f x| ≤ (m.factorial : ℝ) * (energy u * energy w) ∧ Avoids P f ∧
      ∀ v : A n, f (v • X) =
        u (v • z) * u (v • (T • z)) * (w (v • z') * w (v • (T • z'))) := by
  let U := arrowLabels T z ∪ arrowLabels T z'
  let Z (j : Bool × Bool) : Tuples n q :=
    if j.1 then (if j.2 then z else T • z) else (if j.2 then z' else T • z')
  have mem (j : Bool × Bool) (k : Fin q) : Z j k ∈ U := by
    rcases j with ⟨a,b⟩
    cases a <;> cases b
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ k)))
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ k)))
  have all (x : Fin n) (hx : x ∈ U) : ∃ j k, Z j k = x := by
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with h | h
      · obtain ⟨k,_,hk⟩ := mem_image.mp h
        exact ⟨(true,true),k,hk⟩
      obtain ⟨k,_,hk⟩ := mem_image.mp h
      exact ⟨(true,false),k,hk⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨k,_,hk⟩ := mem_image.mp h
      exact ⟨(false,true),k,hk⟩
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    exact ⟨(false,false),k,hk⟩
  let e := U.equivFin.symm
  let X : Tuples n U.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  let E (j : Bool × Bool) : Tuples U.card q :=
    ⟨fun k => e.symm ⟨Z j k,mem j k⟩,
      fun _ _ h => (Z j).injective (congrArg Subtype.val (e.symm.injective h))⟩
  have base (j : Bool × Bool) (k : Fin q) : X (E j k) = Z j k :=
    congrArg Subtype.val (e.apply_symm_apply ⟨Z j k,mem j k⟩)
  let a := fun j k => E j k
  have cov : Incidence.covers a := by
    intro i
    obtain ⟨j,k,hk⟩ := all (X i) (e i).property
    exact ⟨j,(Incidence.mem_letters _ _ _).mpr ⟨k,X.injective ((base j k).trans hk)⟩⟩
  let W (j : Bool × Bool) := if j.1 then u else w
  have harm (j) : Harmonic (W j) := by unfold W; split <;> assumption
  have avoid (j) : Avoids P (W j) := by unfold W; split <;> assumption
  let f (x : Tuples n U.card) := ∏ j, W j (face (E j) x)
  refine ⟨X,f,?_,?_,?_⟩
  · have eq (x : Tuples n U.card) : f x = ∏ j, padded (W j) (x ∘ a j) := by
      unfold f
      apply prod_congr rfl
      intro j _
      exact (padded_at (W j) (face (E j) x)).symm
    simp_rw [eq]
    have bound := Six.MomentSigned.signed a W harm cov
    rw [Fintype.prod_prod_type] at bound
    simp only [Fintype.card_fin, Fintype.prod_bool, W, Bool.false_eq_true,
      ite_false, ite_true, Real.mul_self_sqrt (energy_nonneg _)] at bound
    exact bound
  · intro x hx i l
    obtain ⟨j,hj⟩ := cov l
    obtain ⟨k,hk⟩ := (Incidence.mem_letters _ _ _).mp hj
    have nz : W j (face (E j) x) ≠ 0 := by
      intro bad
      exact hx (prod_eq_zero (mem_univ j) bad)
    rw [← hk]
    exact avoid j _ nz i k
  · intro v
    have move (j : Bool × Bool) : face (E j) (v • X) = v • Z j :=
      congrArg (fun y : Tuples n q => v • y)
        (show face (E j) X = Z j from Function.Embedding.ext (base j))
    unfold f W
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool,move]
    rfl

/-- Lemma 10.2, multiplied by the probability of the prescribed prefix. -/
theorem factorial_bound (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*q ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u) (hw : Harmonic w) (off : Avoids P u) (offw : Avoids P w)
    (T : Equiv.Perm (Fin n)) (z z' : Tuples n q) :
    let m := (arrowLabels T z ∪ arrowLabels T z').card
    |ν.mean (fun v => bit (v • R = P) *
      (u (v • z) * u (v • (T • z)) * (w (v • z') * w (v • (T • z')))))| ≤
      ν.prob (fun v => v • R = P) * ((m.factorial : ℝ) / slots (n-p) m) * (energy u * energy w) := by
  obtain ⟨X,f,small,avoids,act⟩ := Six.MomentMixed.signed T z z' hu hw off offw
  have fit := (Nat.add_le_add_left (arrow_pair_card T z z').2 p).trans room
  have bound := uniform exacts big P R X f avoids fit
  simp_rw [act] at bound
  intro m
  rw [mul_assoc (ν.prob _), ← mul_div_right_comm]
  exact bound.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right small (by unfold slots; positivity)) (ν.prob_nonneg _))

open Six.MomentSection Six.MomentPlacement

variable {d : ℕ} {U : Finset (Fin n)}

/-- Restriction avoids the entire enlarged prefix, including the assigned U-letters. -/
theorem avoids_prefix (e : (↥U ⊕ Fin d) ≃ Fin q)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U) : Avoids P (restrict e u) := by
  intro w hw i j eq
  have hu : P i ∈ U := by
    obtain ⟨y, hy, rfl, hn⟩ := restrict_support e u w hw
    exact (off y hn i (e (.inr j))).resolve_left (fun h => h eq)
  exact avoids_restrict e u ∅ (fun _ _ _ => notMem_empty _) w hw j
    (mem_union_right _ (eq ▸ hu))

/-- A single enlarged prefix prescription fixes the image of each common
fixed letter, with possibly different placements in the two tuples.
The factorial now involves only labels in the free coordinates. -/
theorem section_bound (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*d ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U)
    (T : Equiv.Perm (Fin n)) (z z' : Tuples n q)
    (e e' : (↥U ⊕ Fin d) ≃ Fin q) (ι : ↥U ↪ Fin p)
    (hP : ∀ x, P (ι x) = x.val)
    (hR : ∀ x, z (e (.inl x)) = R (ι x))
    (hR' : ∀ x, z' (e' (.inl x)) = R (ι x))
    (hT : ∀ x, T (R (ι x)) = R (ι x)) :
    let m := (arrowLabels T (project e z) ∪ arrowLabels T (project e' z')).card
    |ν.mean (fun v => bit (v • R = P) *
      (u (v • z) * u (v • (T • z)) * (u (v • z') * u (v • (T • z')))))| ≤
      ν.prob (fun v => v • R = P) * ((m.factorial : ℝ) / slots (n-p) m) *
        (a u U (placement e) * a u U (placement e')) := by
  have bd := Six.MomentMixed.factorial_bound exacts big room P R
    (harmonic_restrict e u hu) (harmonic_restrict e' u hu)
    (avoids_prefix e off) (avoids_prefix e' off) T (project e z) (project e' z')
  have eng (t : (↥U ⊕ Fin d) ≃ Fin q) :
      energy (restrict t u) = a u U (placement t) := energy_restrict t u
  rw [eng, eng] at bd
  intro m
  refine le_trans (le_of_eq (congrArg abs ?_)) bd
  apply ν.congr
  intro v _
  by_cases hv : v • R = P
  · have eval (t : (↥U ⊕ Fin d) ≃ Fin q) (y : Tuples n q)
        (hy : ∀ x, y (t (.inl x)) = R (ι x)) :
        u (v • y) = restrict t u (v • project t y) := by
      refine (restrict_eval t u (v • y) ?_).symm
      intro x
      change v.val (y (t (.inl x))) = x.val
      rw [hy]
      exact (DFunLike.congr_fun hv (ι x)).trans (hP x)
    have move (t : (↥U ⊕ Fin d) ≃ Fin q) (y : Tuples n q)
        (hy : ∀ x, y (t (.inl x)) = R (ι x)) :
        ∀ x, (T • y) (t (.inl x)) = R (ι x) := by
      intro x
      change T (y (t (.inl x))) = R (ι x)
      rw [hy, hT]
    rw [eval e z hR, eval e' z' hR', eval e _ (move e z hR), eval e' _ (move e' z' hR')]
    rfl
  · rw [bit_no hv, zero_mul, zero_mul]

end Six.MomentMixed
end
end

section
/- Six/MomentFibre.lean -/
/-!
# Fourth moment for a prescribed image of the common fixed letters

Paper, lines 401–433. The two placements partition the tuple pairs.
Within a placement pair projection to the free coordinates is injective
and the two projected tuples share no fixed letter. This gives the product
of the two placement masses times the summed price of the free arrows.
-/

open Finset Babai Babai.Alt Babai.Alt.Reading
open Six.MomentSection Six.MomentPlacement Six.MomentArrow
open scoped Classical

noncomputable section
namespace Six.MomentFibre

variable {n k p q d : ℕ} {C : Finset (A n)} {ν : Law C}
  {u : Tuples n q → ℝ} {U D : Finset (Fin n)}

/-- Once all common fixed letters have been prescribed, none remain
among the two projected tuples. -/
theorem project_fresh (T : Equiv.Perm (Fin n)) (r : ↥U ↪ Fin n)
    (hD : ∀ x, x ∈ D ↔ ∃ y, r y = x)
    (e e' : (↥U ⊕ Fin d) ≃ Fin q) (z z' : Tuples n q)
    (h : loops T (univ.image z ∩ univ.image z') = D)
    (hz : ∀ x, z (e (.inl x)) = r x) :
    ∀ x ∈ univ.image (project e z) ∩ univ.image (project e' z'), T x ≠ x := by
  intro x hx hfix
  obtain ⟨hl, hr⟩ := mem_inter.mp hx
  obtain ⟨i, _, hi⟩ := mem_image.mp hl
  obtain ⟨j, _, hj⟩ := mem_image.mp hr
  have hxD : x ∈ D := by
    rw [← h]
    refine mem_filter.mpr ⟨mem_inter.mpr ⟨?_, ?_⟩, hfix⟩
    · exact mem_image.mpr ⟨e (.inr i), mem_univ _, hi⟩
    · exact mem_image.mpr ⟨e' (.inr j), mem_univ _, hj⟩
  obtain ⟨v, hv⟩ := (hD x).mp hxD
  have he : Sum.inl v = Sum.inr i := e.injective
    (z.injective (((hz v).trans hv).trans hi.symm))
  cases he

/-- Sum over any collection of distinct pairs sharing the prescribed
placements. The prefix includes the assignment of the fixed letters. -/
theorem sum_placed (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*d ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U)
    (T : Equiv.Perm (Fin n)) (ι : ↥U ↪ Fin p)
    (hP : ∀ x, P (ι x) = x.val)
    (hT : ∀ x, T (R (ι x)) = R (ι x))
    (hD : ∀ x, x ∈ D ↔ ∃ y, R (ι y) = x)
    (size : Scale n p d)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ))
    (e e' : (↥U ⊕ Fin d) ≃ Fin q)
    (S : Finset (Tuples n q × Tuples n q))
    (hS : ∀ z ∈ S, loops T (univ.image z.1 ∩ univ.image z.2) = D)
    (hl : ∀ z ∈ S, ∀ x, z.1 (e (.inl x)) = R (ι x))
    (hr : ∀ z ∈ S, ∀ x, z.2 (e' (.inl x)) = R (ι x)) :
    (∑ z ∈ S, ν.mean (fun v => bit (v • R = P) *
      (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))))) ≤
      ν.prob (fun v => v • R = P) * (n:ℝ)^(-(43/100:ℝ)*d) *
        (a u U (placement e) * a u U (placement e')) := by
  let F (z : Tuples n q × Tuples n q) := (project e z.1, project e' z.2)
  let g (w : Tuples n d × Tuples n d) :=
    if ∀ x ∈ univ.image w.1 ∩ univ.image w.2, T x ≠ x then price T p w.1 w.2 else 0
  have hinj : Set.InjOn F ↑S := by
    intro z hz w hw heq
    exact Prod.ext
      (project_inj_of_fits e (ι.trans R) (hl z hz) (hl w hw) (congrArg Prod.fst heq))
      (project_inj_of_fits e' (ι.trans R) (hr z hz) (hr w hw) (congrArg Prod.snd heq))
  have hsum : (∑ z ∈ S, g (F z)) ≤ (n:ℝ)^(-(43/100:ℝ)*d) := by
    rw [← sum_image hinj]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (f := g) ?_).trans ?_
    · intro w _ _
      unfold g
      split
      · simp only [price, slots]
        positivity
      · exact le_rfl
    · rw [Fintype.sum_prod_type]
      exact sum_price T size hfix
  let b := ν.prob (fun v => v • R = P)
  let c := a u U (placement e) * a u U (placement e')
  have point (z) (hz : z ∈ S) :
      ν.mean (fun v => bit (v • R = P) *
        (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2))))) ≤
      b * g (F z) * c := by
    have fresh := project_fresh T (ι.trans R) hD e e' z.1 z.2 (hS z hz) (hl z hz)
    unfold g F
    rw [ite_eq_left fresh]
    exact (le_abs_self _).trans (Six.MomentMixed.section_bound exacts big room P R hu off
      T z.1 z.2 e e' ι hP (hl z hz) (hr z hz) hT)
  refine (sum_le_sum point).trans ?_
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (ν.prob_nonneg _))
    (mul_nonneg (a_nonneg _ _ _) (a_nonneg _ _ _))

/-- The complete contribution of all pairs with the same set of common
fixed letters D, conditional on a given assignment from D onto U. -/
theorem sum_fibre (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*d ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U)
    (T : Equiv.Perm (Fin n)) (ι : ↥U ↪ Fin p)
    (hP : ∀ x, P (ι x) = x.val)
    (hT : ∀ x, T (R (ι x)) = R (ι x))
    (hD : ∀ x, x ∈ D ↔ ∃ y, R (ι y) = x)
    (hd : U.card + d = q)
    (size : Scale n p d)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ)) :
    (∑ z : Tuples n q × Tuples n q with loops T (univ.image z.1 ∩ univ.image z.2) = D,
      ν.mean (fun v => bit (v • R = P) *
        (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))))) ≤
      ν.prob (fun v => v • R = P) * (n:ℝ)^(-(43/100:ℝ)*d) *
        (∑ φ : ↥U ↪ Fin q, ∑ ψ : ↥U ↪ Fin q, a u U φ * a u U ψ) := by
  let S := univ.filter (fun z : Tuples n q × Tuples n q =>
    loops T (univ.image z.1 ∩ univ.image z.2) = D)
  let F (z : Tuples n q × Tuples n q) := ν.mean (fun v => bit (v • R = P) *
    (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))))
  have place (z : Tuples n q × Tuples n q) :
      ∃ w : (↥U ↪ Fin q) × (↥U ↪ Fin q), z ∈ S →
        (∀ x, z.1 (w.1 x) = R (ι x)) ∧ (∀ x, z.2 (w.2 x) = R (ι x)) := by
    by_cases hz : z ∈ S
    · have both (x : ↥U) : R (ι x) ∈ univ.image z.1 ∩ univ.image z.2 := by
        have hm : R (ι x) ∈ D := (hD _).mpr ⟨x, rfl⟩
        rw [← (mem_filter.mp hz).2] at hm
        exact (mem_filter.mp hm).1
      obtain ⟨φ, hφ, _⟩ := placement_unique_of_image (ι.trans R) z.1
        (fun x => (mem_inter.mp (both x)).1)
      obtain ⟨ψ, hψ, _⟩ := placement_unique_of_image (ι.trans R) z.2
        (fun x => (mem_inter.mp (both x)).2)
      exact ⟨(φ, ψ), fun _ => ⟨hφ, hψ⟩⟩
    · let φ := U.equivFin.toEmbedding.trans (Fin.castLEEmb (show U.card ≤ q by omega))
      exact ⟨(φ,φ), fun h => False.elim (hz h)⟩
  choose G hG using place
  have hmap : ∀ z ∈ S, G z ∈ univ := fun z _ => mem_univ _
  have part (w : (↥U ↪ Fin q) × (↥U ↪ Fin q)) :
      (∑ z ∈ S with G z = w, F z) ≤
        ν.prob (fun v => v • R = P) * (n:ℝ)^(-(43/100:ℝ)*d) *
          (a u U w.1 * a u U w.2) := by
    obtain ⟨e, he⟩ := frame_exists w.1 hd
    obtain ⟨e', he'⟩ := frame_exists w.2 hd
    have hφ : placement e = w.1 := Function.Embedding.ext he
    have hψ : placement e' = w.2 := Function.Embedding.ext he'
    conv_rhs => rw [← hφ, ← hψ]
    refine sum_placed exacts big room P R hu off T ι hP hT hD size hfix e e' _
      (fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).2) ?_ ?_
    · intro z hz x
      obtain ⟨hs, hzw⟩ := mem_filter.mp hz
      rw [he, ← hzw]
      exact (hG z hs).1 x
    · intro z hz x
      obtain ⟨hs, hzw⟩ := mem_filter.mp hz
      rw [he', ← hzw]
      exact (hG z hs).2 x
  change (∑ z ∈ S, F z) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap F]
  refine (sum_le_sum fun w _ => part w).trans_eq ?_
  rw [← mul_sum, Fintype.sum_prod_type]

end Six.MomentFibre
end
end

section
/- Six/MomentDisintegrate.lean -/
/-!
The common fixed letters in paper.tex, lines 401–406 and 423–434.
The event prescribing two disjoint tuples is one ordinary tuple event.
For a function of the second image set each ordering has equal weight,
so the conditional average is over subsets of the complementary alphabet.
-/

noncomputable section
open Finset Babai Babai.Alt
open scoped Classical
namespace Six.MomentDisintegrate

variable {n k p m : ℕ} {C : Finset (A n)} {ν : Law C}

/-- Read a finite set of letters in a fixed order. -/
def listed (D : Finset (Fin n)) : Tuples n D.card :=
  D.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem listed_image (D : Finset (Fin n)) : univ.image (listed D) = D := by
  ext x
  constructor
  · rintro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (D.equivFin.symm i).property
  · intro hx
    exact mem_image.mpr ⟨D.equivFin ⟨x,hx⟩, mem_univ _,
      congrArg Subtype.val (D.equivFin.symm_apply_apply ⟨x,hx⟩)⟩

theorem apart_listed {R : Tuples n p} {D : Finset (Fin n)} (dis : ∀ i, R i ∉ D) :
    Apart R (listed D) := by
  intro i j e
  apply dis i
  rw [e]
  exact (D.equivFin.symm j).property

/-- A simultaneous prescription on two disjoint tuples. -/
def join (P : Tuples n p) (Y : Tuples n m) (h : Apart P Y) : Tuples n (p+m) :=
  h.join.choose

@[simp] theorem cut_join (P : Tuples n p) (Y : Tuples n m) (h : Apart P Y) :
    cut p m (join P Y h) = (P,Y) := h.join.choose_spec

@[simp] theorem join_left (P : Tuples n p) (Y : Tuples n m) (h : Apart P Y) (i : Fin p) :
    join P Y h (Fin.castAddEmb m i) = P i :=
  DFunLike.congr_fun (congrArg Prod.fst (cut_join P Y h)) i

@[simp] theorem join_right (P : Tuples n p) (Y : Tuples n m) (h : Apart P Y) (i : Fin m) :
    join P Y h (Fin.natAddEmb p i) = Y i :=
  DFunLike.congr_fun (congrArg Prod.snd (cut_join P Y h)) i

theorem joint_eq {P R : Tuples n p} {X Y : Tuples n m}
    (hr : Apart R X) (hp : Apart P Y) (v : A n) :
    (v • R = P ∧ v • X = Y) ↔ v • join R X hr = join P Y hp := by
  rw [← (cut_inj p m).eq_iff (a := v • join R X hr), cut_action, cut_join, cut_join,
    Prod.smul_mk, Prod.mk.injEq]

theorem joint_prob {P R : Tuples n p} {X Y : Tuples n m}
    (hr : Apart R X) (hp : Apart P Y) :
    ν.prob (fun v => v • R = P ∧ v • X = Y) =
      ν.prob (fun v => v • join R X hr = join P Y hp) :=
  ν.prob_congr fun v _ => joint_eq hr hp v

theorem apart_subset (P : Tuples n p) (Y : Tuples n m) :
    Apart P Y ↔ univ.image Y ⊆ univ \ univ.image P := by
  constructor
  · intro h x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro bad
    obtain ⟨i,_,eq⟩ := mem_image.mp bad
    exact h i j eq
  · intro h i j e
    exact (mem_sdiff.mp (h (mem_image_of_mem Y (mem_univ j)))).2
      (mem_image.mpr ⟨i, mem_univ _, e⟩)

theorem image_card (Y : Tuples n m) : (univ.image Y).card = m := by
  rw [card_image_of_injective _ Y.injective, card_univ, Fintype.card_fin]

theorem complement_card (P : Tuples n p) : (univ \ univ.image P).card = n-p := by
  rw [card_sdiff_of_subset (subset_univ _), image_card, card_univ, Fintype.card_fin]

/-- Fibres of the image map are exactly the orderings of the subset. -/
theorem sum_apart (P : Tuples n p) (m : ℕ) (g : Finset (Fin n) → ℝ) :
    (∑ Y : Tuples n m with Apart P Y, g (univ.image Y)) =
      (m.factorial:ℝ) * ∑ U ∈ (univ \ univ.image P).powersetCard m, g U := by
  let A := univ \ univ.image P
  let S := univ.filter (fun Y : Tuples n m => Apart P Y)
  let label (Y : Tuples n m) := univ.image Y
  have maps : ∀ Y ∈ S, label Y ∈ A.powersetCard m := fun Y hY =>
    mem_powersetCard.mpr ⟨(apart_subset P Y).mp (mem_filter.mp hY).2, image_card Y⟩
  rw [← sum_fiberwise_of_maps_to maps (fun Y => g (label Y)), mul_sum]
  refine sum_congr rfl fun U hU => ?_
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hU
  have fibre : (S.filter fun Y => label Y = U) = trays m U := by
    ext Y
    simp only [S, mem_filter, mem_univ, true_and, mem_trays]
    constructor
    · intro h i
      rw [← h.2]
      exact mem_image_of_mem Y (mem_univ i)
    · intro h
      have eq : label Y = U := by
        refine eq_of_subset_of_card_le ?_ (by rw [card]; exact (image_card Y).ge)
        intro y hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        exact h i
      exact ⟨(apart_subset P Y).mpr (eq.le.trans sub), eq⟩
  calc
    _ = ∑ _Y ∈ S.filter (fun Y => label Y = U), g U :=
      sum_congr rfl fun _ hY => congrArg g (mem_filter.mp hY).2
    _ = _ := by
      rw [fibre, sum_const, nsmul_eq_mul, trays_card, slots, card, Nat.descFactorial_self]

/-- Exact disintegration with an arbitrary ordered second tuple. -/
theorem ordered (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (P R : Tuples n p) (X : Tuples n m) (g : Finset (Fin n) → ℝ)
    (room : p+m ≤ 2*k) (dis : Apart R X) :
    (∑ Y : Tuples n m with Apart P Y,
      ν.prob (fun v => v • R = P ∧ v • X = Y) * g (univ.image Y)) =
      ν.prob (fun v => v • R = P) *
        (∑ U ∈ (univ \ univ.image P).powersetCard m, g U) /
        ((univ \ univ.image P).card.choose m:ℝ) := by
  let f (Y : Tuples n m) := if Apart P Y then g (univ.image Y) else 0
  have off : Avoids P f := fun Y hy => by
    by_contra bad
    exact hy (ite_eq_right bad)
  have h := Reading.Arrow.uniform_apart exacts P R X f off room dis
  rw [joint_test] at h
  simp only [f, ite_mul, zero_mul, ← sum_filter] at h
  rw [sum_apart, slots, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h
  refine Eq.trans (sum_congr rfl fun Y _ => mul_comm _ _) (h.trans ?_)
  rw [complement_card, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    mul_div_assoc]

theorem disintegrate (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (P R : Tuples n p) (D : Finset (Fin n)) (g : Finset (Fin n) → ℝ)
    (room : p+D.card ≤ 2*k) (dis : ∀ i, R i ∉ D) :
    (∑ Y : Tuples n D.card with Apart P Y,
      ν.prob (fun v => v • R = P ∧ v • listed D = Y) * g (univ.image Y)) =
      ν.prob (fun v => v • R = P) *
        (∑ U ∈ (univ \ univ.image P).powersetCard D.card, g U) /
        ((univ \ univ.image P).card.choose D.card:ℝ) :=
  ordered exacts P R (listed D) g room (apart_listed dis)

open Six.MomentPlacement

/-- Apply the ordering-free estimate to the pair of squared section masses. -/
theorem placement_bound {q : ℕ} (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (P R : Tuples n p) (D : Finset (Fin n)) (f : Tuples n q → ℝ)
    (room : p+D.card ≤ 2*k) (dis : ∀ i, R i ∉ D) (norm : energy f ≤ 1) :
    (∑ Y : Tuples n D.card with Apart P Y,
      ν.prob (fun v => v • R = P ∧ v • listed D = Y) *
        (∑ φ : ↥(univ.image Y) ↪ Fin q, ∑ ψ : ↥(univ.image Y) ↪ Fin q,
          a f (univ.image Y) φ * a f (univ.image Y) ψ)) ≤
      ν.prob (fun v => v • R = P) *
        ((q.choose D.card : ℝ) / ((n-p).choose D.card:ℝ)) := by
  let A := univ \ univ.image P
  let g (U : Finset (Fin n)) := ∑ φ : ↥U ↪ Fin q, ∑ ψ : ↥U ↪ Fin q, a f U φ * a f U ψ
  refine (disintegrate exacts P R D g room dis).trans_le ?_
  rw [mul_div_assoc, ← complement_card P]
  exact mul_le_mul_of_nonneg_left (mean_placement_pair f A D.card norm) (ν.prob_nonneg _)

end Six.MomentDisintegrate
end
end

section
/- Six/MomentSplit.lean -/
/-!
# Conditioning a pair of tuples on its common fixed letters

Paper, lines 397–407. Expand the square, then fix the exact set D and the ordered
image of its letters. An assignment hitting R contributes zero by avoidance.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading
open Six.MomentArrow Six.MomentDisintegrate
open scoped Classical
namespace Six.MomentSplit
variable {n q p k : ℕ} {C : Finset (A n)} {ν : Law C}
  (P R : Tuples n p) (u : Tuples n q → ℝ) (T : Equiv.Perm (Fin n))

abbrev Pair (n q : ℕ) := Tuples n q × Tuples n q

def common (z : Pair n q) := loops T (univ.image z.1 ∩ univ.image z.2)

def pairTerm (z : Pair n q) (v : A n) :=
  u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))

def fibre (D : Finset (Fin n)) (ν : Law C) :=
  ∑ z : Pair n q with common T z = D,
    ν.mean (fun v => bit (v • R = P) * pairTerm u T z v)

theorem expand (ν : Law C) :
    ν.mean (fun v => bit (v • R = P) *
      (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2) =
      ∑ D ∈ (loops T univ).powerset, fibre P R u T D ν := by
  have maps : ∀ z ∈ (univ : Finset (Pair n q)), common T z ∈ (loops T univ).powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset_filter _ (subset_univ _))
  have h (v : A n) :
      bit (v • R = P) * (∑ z : Tuples n q, u (v • z) * u (v • (T • z)))^2 =
        ∑ z : Pair n q, bit (v • R = P) * pairTerm u T z v := by
    rw [Fintype.sum_prod_type,sq,sum_mul]
    simp only [pairTerm,mul_sum]
  simp_rw [h]
  rw [ν.linear_sum univ (fun z v => bit (v • R = P) * pairTerm u T z v)]
  exact (sum_fiberwise_of_maps_to maps _).symm

theorem fibre_zero (ν : Law C) (off : Avoids P u)
    (D : Finset (Fin n)) (hit : ¬ ∀ i, R i ∉ D) : fibre P R u T D ν = 0 := by
  unfold fibre
  push Not at hit
  obtain ⟨i,hi⟩ := hit
  refine sum_eq_zero fun z hz => ?_
  rw [← (mem_filter.mp hz).2] at hi
  obtain ⟨j,_,hj⟩ := mem_image.mp (mem_inter.mp (mem_filter.mp hi).1).1
  refine (ν.congr fun v _ => ?_).trans (ν.const 0)
  by_cases h : v • R = P
  · have hu : u (v • z.1) = 0 := by
      by_contra bad
      apply off _ bad i j
      rw [← h]
      exact congrArg v.val hj.symm
    simp only [pairTerm,hu,zero_mul,mul_zero]
  · rw [bit_no h,zero_mul]

theorem fibre_large (ν : Law C) (D : Finset (Fin n)) (large : q < D.card) :
    fibre P R u T D ν = 0 := by
  refine sum_eq_zero fun z hz => ?_
  have sub : common T z ⊆ univ.image z.1 :=
    (filter_subset _ _).trans inter_subset_left
  rw [(mem_filter.mp hz).2] at sub
  exact (large.not_ge ((card_le_card sub).trans_eq (image_card _))).elim

theorem split (ν : Law C) (D : Finset (Fin n)) (dis : ∀ i, R i ∉ D) :
    fibre P R u T D ν = ∑ Y : Tuples n D.card with Apart P Y,
      ∑ z : Pair n q with common T z = D,
        ν.mean (fun v => bit (v • R = P ∧ v • listed D = Y) * pairTerm u T z v) := by
  unfold fibre
  rw [sum_comm (s := univ.filter (fun Y : Tuples n D.card => Apart P Y))]
  refine sum_congr rfl fun z _ => ?_
  rw [← ν.linear_sum _ (fun Y v => bit (v • R = P ∧ v • listed D = Y) * pairTerm u T z v)]
  apply ν.congr
  intro v _
  by_cases hv : v • R = P
  · have valid : Apart P (v • listed D) := by
      rw [← hv]
      intro i j he
      exact apart_listed dis i j (v.val.injective he)
    rw [sum_eq_single_of_mem (v • listed D) (mem_filter.mpr ⟨mem_univ _,valid⟩)]
    · simp only [hv,true_and]
    · intro Y _ hY
      rw [bit_no (fun h => hY h.2.symm),zero_mul]
  · rw [bit_no hv,zero_mul]
    exact (sum_eq_zero fun _ _ => by rw [bit_no (fun h => hv h.1),zero_mul]).symm
end Six.MomentSplit

end
end

section
/- Six/MomentWideFibre.lean -/
/-!
# Averaging the refined two-section bound

The same disintegration as in Six.MomentFibre and Six.MomentJoint now uses the
singleton price, as required at paper lines 1066–1086, 2502–2505 and 3230.
-/

noncomputable section
open Finset Babai Babai.Alt Babai.Alt.Reading
open Six.MomentSection Six.MomentPlacement Six.MomentWideArrow
open Six.MomentArrow (loops)
open Six.MomentFibre (project_fresh)
open scoped Classical
namespace Six.MomentWideFibre

variable {n k p q d : ℕ} {C : Finset (A n)} {ν : Law C}
  {u : Tuples n q → ℝ} {U D : Finset (Fin n)}
/-- Sum over any collection of distinct pairs sharing the prescribed
placements. The prefix includes the assignment of the fixed letters. -/
theorem sum_placed (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*d ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U)
    (T : Equiv.Perm (Fin n)) (ι : ↥U ↪ Fin p)
    (hP : ∀ x, P (ι x) = x.val)
    (hT : ∀ x, T (R (ι x)) = R (ι x))
    (hD : ∀ x, x ∈ D ↔ ∃ y, R (ι y) = x)
    (size : Scale n p d)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (545/1000:ℝ))
    (e e' : (↥U ⊕ Fin d) ≃ Fin q)
    (S : Finset (Tuples n q × Tuples n q))
    (hS : ∀ z ∈ S, loops T (univ.image z.1 ∩ univ.image z.2) = D)
    (hl : ∀ z ∈ S, ∀ x, z.1 (e (.inl x)) = R (ι x))
    (hr : ∀ z ∈ S, ∀ x, z.2 (e' (.inl x)) = R (ι x)) :
    (∑ z ∈ S, ν.mean (fun v => bit (v • R = P) *
      (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))))) ≤
      ν.prob (fun v => v • R = P) * (n:ℝ)^(-(4546/10000:ℝ)*d) *
        (a u U (placement e) * a u U (placement e')) := by
  let F (z : Tuples n q × Tuples n q) := (project e z.1, project e' z.2)
  let g (w : Tuples n d × Tuples n d) :=
    if ∀ x ∈ univ.image w.1 ∩ univ.image w.2, T x ≠ x then price T p w.1 w.2 else 0
  have hinj : Set.InjOn F ↑S := by
    intro z hz w hw heq
    exact Prod.ext
      (project_inj_of_fits e (ι.trans R) (hl z hz) (hl w hw) (congrArg Prod.fst heq))
      (project_inj_of_fits e' (ι.trans R) (hr z hz) (hr w hw) (congrArg Prod.snd heq))
  have hsum : (∑ z ∈ S, g (F z)) ≤ (n:ℝ)^(-(4546/10000:ℝ)*d) := by
    rw [← sum_image hinj]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (f := g) ?_).trans ?_
    · intro w _ _
      unfold g
      split
      · simp only [price,slots,loss]
        positivity
      · exact le_rfl
    · rw [Fintype.sum_prod_type]
      exact sum_price T size hfix
  let b := ν.prob (fun v => v • R = P)
  let c := a u U (placement e) * a u U (placement e')
  have point (z) (hz : z ∈ S) :
      ν.mean (fun v => bit (v • R = P) *
        (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2))))) ≤
      b * g (F z) * c := by
    have fresh := project_fresh T (ι.trans R) hD e e' z.1 z.2 (hS z hz) (hl z hz)
    unfold g F
    rw [ite_eq_left fresh]
    exact (le_abs_self _).trans (Six.MomentWideMixed.section_bound exacts big room P R hu off
      T z.1 z.2 e e' ι hP (hl z hz) (hr z hz) hT)
  refine (sum_le_sum point).trans ?_
  rw [← sum_mul, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (ν.prob_nonneg _))
    (mul_nonneg (a_nonneg _ _ _) (a_nonneg _ _ _))

/-- The complete contribution of all pairs with the same set of common
fixed letters D, conditional on a given assignment from D onto U. -/
theorem sum_fibre (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+4*d ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u)
    (off : ∀ y, u y ≠ 0 → ∀ i j, P i ≠ y j ∨ P i ∈ U)
    (T : Equiv.Perm (Fin n)) (ι : ↥U ↪ Fin p)
    (hP : ∀ x, P (ι x) = x.val)
    (hT : ∀ x, T (R (ι x)) = R (ι x))
    (hD : ∀ x, x ∈ D ↔ ∃ y, R (ι y) = x)
    (hd : U.card + d = q)
    (size : Scale n p d)
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (545/1000:ℝ)) :
    (∑ z : Tuples n q × Tuples n q with loops T (univ.image z.1 ∩ univ.image z.2) = D,
      ν.mean (fun v => bit (v • R = P) *
        (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))))) ≤
      ν.prob (fun v => v • R = P) * (n:ℝ)^(-(4546/10000:ℝ)*d) *
        (∑ φ : ↥U ↪ Fin q, ∑ ψ : ↥U ↪ Fin q, a u U φ * a u U ψ) := by
  let S := univ.filter (fun z : Tuples n q × Tuples n q =>
    loops T (univ.image z.1 ∩ univ.image z.2) = D)
  let F (z : Tuples n q × Tuples n q) := ν.mean (fun v => bit (v • R = P) *
    (u (v • z.1) * u (v • (T • z.1)) * (u (v • z.2) * u (v • (T • z.2)))))
  have place (z : Tuples n q × Tuples n q) :
      ∃ w : (↥U ↪ Fin q) × (↥U ↪ Fin q), z ∈ S →
        (∀ x, z.1 (w.1 x) = R (ι x)) ∧ (∀ x, z.2 (w.2 x) = R (ι x)) := by
    by_cases hz : z ∈ S
    · have both (x : ↥U) : R (ι x) ∈ univ.image z.1 ∩ univ.image z.2 := by
        have hm : R (ι x) ∈ D := (hD _).mpr ⟨x, rfl⟩
        rw [← (mem_filter.mp hz).2] at hm
        exact (mem_filter.mp hm).1
      obtain ⟨φ, hφ, _⟩ := placement_unique_of_image (ι.trans R) z.1
        (fun x => (mem_inter.mp (both x)).1)
      obtain ⟨ψ, hψ, _⟩ := placement_unique_of_image (ι.trans R) z.2
        (fun x => (mem_inter.mp (both x)).2)
      exact ⟨(φ, ψ), fun _ => ⟨hφ, hψ⟩⟩
    · let φ := U.equivFin.toEmbedding.trans (Fin.castLEEmb (show U.card ≤ q by omega))
      exact ⟨(φ,φ), fun h => False.elim (hz h)⟩
  choose G hG using place
  have hmap : ∀ z ∈ S, G z ∈ univ := fun z _ => mem_univ _
  have part (w : (↥U ↪ Fin q) × (↥U ↪ Fin q)) :
      (∑ z ∈ S with G z = w, F z) ≤
        ν.prob (fun v => v • R = P) * (n:ℝ)^(-(4546/10000:ℝ)*d) *
          (a u U w.1 * a u U w.2) := by
    obtain ⟨e, he⟩ := frame_exists w.1 hd
    obtain ⟨e', he'⟩ := frame_exists w.2 hd
    have hφ : placement e = w.1 := Function.Embedding.ext he
    have hψ : placement e' = w.2 := Function.Embedding.ext he'
    conv_rhs => rw [← hφ, ← hψ]
    refine sum_placed exacts big room P R hu off T ι hP hT hD size hfix e e' _
      (fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).2) ?_ ?_
    · intro z hz x
      obtain ⟨hs, hzw⟩ := mem_filter.mp hz
      rw [he, ← hzw]
      exact (hG z hs).1 x
    · intro z hz x
      obtain ⟨hs, hzw⟩ := mem_filter.mp hz
      rw [he', ← hzw]
      exact (hG z hs).2 x
  change (∑ z ∈ S, F z) ≤ _
  rw [← sum_fiberwise_of_maps_to hmap F]
  refine (sum_le_sum fun w _ => part w).trans_eq ?_
  rw [← mul_sum, Fintype.sum_prod_type]


open Six.MomentDisintegrate Six.MomentSplit
theorem sum_joint (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+D.card+4*(q-D.card) ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (Y : Tuples n D.card)
    (hY : Apart P Y) (hX : ∀ i, R i ∉ D)
    (hD : D ⊆ loops T univ) (hq : D.card ≤ q)
    (size : Scale n (p+D.card) (q-D.card))
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (545/1000:ℝ)) :
    (∑ z : Pair n q with common T z = D,
      ν.mean (fun v => bit (v • R = P ∧ v • listed D = Y) * pairTerm u T z v)) ≤
      ν.prob (fun v => v • R = P ∧ v • listed D = Y) *
        (∑ φ : ↥(univ.image Y) ↪ Fin q, ∑ ψ : ↥(univ.image Y) ↪ Fin q,
          a u (univ.image Y) φ * a u (univ.image Y) ψ) *
        (n:ℝ)^(-(4546/10000:ℝ)* (↑(q-D.card:ℕ):ℝ)) := by
  let U := univ.image Y
  let X := listed D
  have hx : Apart R X := apart_listed hX
  let P' := Six.MomentDisintegrate.join P Y hY
  let R' := Six.MomentDisintegrate.join R X hx
  obtain ⟨c, hc, _⟩ := Six.MomentSection.placement_unique_of_image
    (U := U) (Function.Embedding.subtype _) Y (fun x => x.property)
  let ι := c.trans (Fin.natAddEmb p)
  have hP (x : ↥U) : P' (ι x) = x.val :=
    (join_right P Y hY (c x)).trans (hc x)
  have hR (x : ↥U) : R' (ι x) = X (c x) := join_right R X hx (c x)
  have rangeX (x) : x ∈ D ↔ ∃ y, R' (ι y) = x := by
    have hxD : univ.image X = D := listed_image D
    conv_lhs => rw [← hxD]
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      let y : ↥U := ⟨Y i, mem_image_of_mem Y (mem_univ i)⟩
      have hy : c y = i := Y.injective (hc y)
      exact ⟨y, (hR y).trans (congrArg X hy)⟩
    · rintro ⟨y, rfl⟩
      exact mem_image.mpr ⟨c y, mem_univ _, (hR y).symm⟩
  have hT (x) : T (R' (ι x)) = R' (ι x) :=
    (mem_filter.mp (hD ((rangeX _).mpr ⟨x, rfl⟩))).2
  have off' : ∀ y, u y ≠ 0 → ∀ i j, P' i ≠ y j ∨ P' i ∈ U := by
    intro y hy i j
    induction i using Fin.addCases with
    | left l =>
      left
      change P' (Fin.castAddEmb D.card l) ≠ y j
      rw [show P' (Fin.castAddEmb D.card l) = P l from join_left P Y hY l]
      exact off y hy l j
    | right r =>
      right
      change P' (Fin.natAddEmb p r) ∈ U
      rw [show P' (Fin.natAddEmb p r) = Y r from join_right P Y hY r]
      exact mem_image_of_mem Y (mem_univ _)
  have hd : U.card + (q-D.card) = q := by
    unfold U
    rw [image_card, Nat.add_sub_of_le hq]
  have bound := sum_fibre exacts big room P' R' hu off'
    T ι hP hT rangeX hd size hfix
  rw [joint_prob hx hY, mul_right_comm]
  refine le_trans (le_of_eq ?_) bound
  apply sum_congr rfl
  intro z _
  apply ν.congr
  intro v _
  rw [joint_eq hx hY v]
  rfl

end Six.MomentWideFibre
end
end

section
/- Six/MomentJoint.lean -/
/-!
# A prescribed ordered image of the common fixed set

Paper, lines 401–407 and 423–433. Extend the prefix by an ordering of the
set D and its ordered image Y. The sum over the two placements then has
exactly the form needed for the uniform average over the image set.
-/

open Finset Babai Babai.Alt
open Six.MomentPlacement Six.MomentArrow Six.MomentDisintegrate Six.MomentSplit
open scoped Classical

noncomputable section
namespace Six.MomentJoint

variable {n k p q : ℕ} {C : Finset (A n)} {ν : Law C}
  {u : Tuples n q → ℝ} {D : Finset (Fin n)}

theorem sum_joint (exacts : ∀ h ≤ 2*k, ν.Mixes (Tuples n h) 0)
    (big : 4*k ≤ n) (room : p+D.card+4*(q-D.card) ≤ 2*k)
    (P R : Tuples n p) (hu : Harmonic u) (off : Avoids P u)
    (T : Equiv.Perm (Fin n)) (Y : Tuples n D.card)
    (hY : Apart P Y) (hX : ∀ i, R i ∉ D)
    (hD : D ⊆ loops T univ) (hq : D.card ≤ q)
    (size : Scale n (p+D.card) (q-D.card))
    (hfix : ((loops T univ).card : ℝ) ≤ (n:ℝ) ^ (677/1000:ℝ)) :
    (∑ z : Pair n q with common T z = D,
      ν.mean (fun v => bit (v • R = P ∧ v • listed D = Y) * pairTerm u T z v)) ≤
      ν.prob (fun v => v • R = P ∧ v • listed D = Y) *
        (∑ φ : ↥(univ.image Y) ↪ Fin q, ∑ ψ : ↥(univ.image Y) ↪ Fin q,
          a u (univ.image Y) φ * a u (univ.image Y) ψ) *
        (n:ℝ)^(-(43/100:ℝ)* (↑(q-D.card:ℕ):ℝ)) := by
  let U := univ.image Y
  let X := listed D
  have hx : Apart R X := apart_listed hX
  let P' := Six.MomentDisintegrate.join P Y hY
  let R' := Six.MomentDisintegrate.join R X hx
  obtain ⟨c, hc, _⟩ := Six.MomentSection.placement_unique_of_image
    (U := U) (Function.Embedding.subtype _) Y (fun x => x.property)
  let ι := c.trans (Fin.natAddEmb p)
  have hP (x : ↥U) : P' (ι x) = x.val :=
    (join_right P Y hY (c x)).trans (hc x)
  have hR (x : ↥U) : R' (ι x) = X (c x) := join_right R X hx (c x)
  have rangeX (x) : x ∈ D ↔ ∃ y, R' (ι y) = x := by
    have hxD : univ.image X = D := listed_image D
    conv_lhs => rw [← hxD]
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      let y : ↥U := ⟨Y i, mem_image_of_mem Y (mem_univ i)⟩
      have hy : c y = i := Y.injective (hc y)
      exact ⟨y, (hR y).trans (congrArg X hy)⟩
    · rintro ⟨y, rfl⟩
      exact mem_image.mpr ⟨c y, mem_univ _, (hR y).symm⟩
  have hT (x) : T (R' (ι x)) = R' (ι x) :=
    (mem_filter.mp (hD ((rangeX _).mpr ⟨x, rfl⟩))).2
  have off' : ∀ y, u y ≠ 0 → ∀ i j, P' i ≠ y j ∨ P' i ∈ U := by
    intro y hy i j
    induction i using Fin.addCases with
    | left l =>
      left
      change P' (Fin.castAddEmb D.card l) ≠ y j
      rw [show P' (Fin.castAddEmb D.card l) = P l from join_left P Y hY l]
      exact off y hy l j
    | right r =>
      right
      change P' (Fin.natAddEmb p r) ∈ U
      rw [show P' (Fin.natAddEmb p r) = Y r from join_right P Y hY r]
      exact mem_image_of_mem Y (mem_univ _)
  have hd : U.card + (q-D.card) = q := by
    unfold U
    rw [image_card, Nat.add_sub_of_le hq]
  have bound := Six.MomentFibre.sum_fibre exacts big room P' R' hu off'
    T ι hP hT rangeX hd size hfix
  rw [joint_prob hx hY, mul_right_comm]
  refine le_trans (le_of_eq ?_) bound
  apply sum_congr rfl
  intro z _
  apply ν.congr
  intro v _
  rw [joint_eq hx hY v]
  rfl

end Six.MomentJoint
end
end
