import Ten.StableRows
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Ten.RowMoves

/-!
# Counting arrows leaving a set

A permutation gives at most one incoming arrow to a newly chosen
letter. When no old arrow ends there and the new arrow goes outside,
the number of arrows leaving the set increases.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {X : Type*} [Fintype X] (w : Perm X)

def leaving (A : Finset X) := A.filter fun a => w a ∉ A

def fee (A : Finset X) := (1/10:ℝ)^(leaving w A).card

omit [Fintype X] in
theorem feePos (A : Finset X) : 0 < fee w A := by unfold fee;positivity

omit [Fintype X] in
theorem leftCount (A : Finset X) (a : X) :
    (leaving w A).card ≤ (leaving w (insert a A)).card + 1 := by
  have e : leaving w A ⊆ insert (w.symm a) (leaving w (insert a A)) := by
    intro u hu
    obtain ⟨h,k⟩ := mem_filter.mp hu
    by_cases h' : w u = a
    · exact mem_insert.mpr (.inl (w.eq_symm_apply.mpr h'))
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_insert_of_mem h,
      fun v => (mem_insert.mp v).elim h' k⟩))
  exact (card_le_card e).trans (card_insert_le _ _)

omit [Fintype X] in
theorem addFee (A : Finset X) (a : X) : fee w (insert a A) ≤ 10 * fee w A := by
  have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
    (leftCount w A a)
  rw [pow_succ] at e
  unfold fee
  linarith only [e]

omit [Fintype X] in
theorem sameFee {A : Finset X} {a : X} (fresh : a ∉ A.map w.toEmbedding) :
    leaving w A ⊆ leaving w (insert a A) := by
  intro u hu
  obtain ⟨h,k⟩ := mem_filter.mp hu
  refine mem_filter.mpr ⟨mem_insert_of_mem h,fun v => ?_⟩
  exact (mem_insert.mp v).elim (fun e => fresh (mem_map.mpr ⟨_,h,e⟩)) k

omit [Fintype X] in
theorem decFee {A : Finset X} {a : X} (fresh : a ∉ A.map w.toEmbedding)
    (ha : a ∉ A) (hb : w a ∉ A) (move : w a ≠ a) :
    fee w (insert a A) ≤ (1/10:ℝ)*fee w A := by
  have h : insert a (leaving w A) ⊆ leaving w (insert a A) :=
    insert_subset (mem_filter.mpr ⟨mem_insert_self _ _,fun e =>
      (mem_insert.mp e).elim move hb⟩) (sameFee w fresh)
  have e := card_le_card h
  rw [card_insert_of_notMem (show a ∉ leaving w A from
    fun h => ha (mem_filter.mp h).1)] at e
  unfold fee
  rw [← pow_succ']
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) e

def stationary := univ.filter fun i => w i = i

def bad (A : Finset X) := A ∪ (A.map w.toEmbedding ∪ A.map w.symm.toEmbedding)

omit [Fintype X] in
theorem fewBad (A : Finset X) : (bad w A).card ≤ 3*A.card := by
  have h := card_union_le (A.map w.toEmbedding) (A.map w.symm.toEmbedding)
  rw [card_map,card_map] at h
  exact (card_union_le A _).trans (by omega)

end Ten.Reload
end

/-!
## One random insertion
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {X : Type*} [Fintype X] (w : Perm X)

theorem charge (A : Finset X) (a : X) : fee w (insert a A) ≤
    (1/10:ℝ)*fee w A + (if a ∈ stationary w then fee w A else 0) +
    (if a ∈ bad w A then 10*fee w A else 0) := by
  have h := feePos w A
  by_cases e : a ∈ bad w A
  · rw [ite_eq_left e]
    apply (addFee w A a).trans
    split <;> linarith only [h]
  rw [ite_eq_right e,add_zero]
  have p : a ∉ A := fun r => e (mem_union.mpr (.inl r))
  have q : a ∉ A.map w.toEmbedding :=
    fun r => e (mem_union.mpr (.inr (mem_union.mpr (.inl r))))
  have r : w a ∉ A := fun v => e (mem_union.mpr (.inr (mem_union.mpr
    (.inr (mem_map.mpr ⟨w a,v,w.symm_apply_apply a⟩)))))
  split
  next =>
    have u : fee w (insert a A) ≤ fee w A :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card (sameFee w q))
    linarith only [h,u]
  next u =>
    rw [add_zero]
    exact decFee w q p r (fun h => u (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem feeSum (A : Finset X)
    (move : 10*(stationary w).card ≤ 6*Fintype.card X)
    (small : 1000*A.card ≤ Fintype.card X) :
    ∑ a : X, fee w (insert a A) ≤
      (↑((univ \ A).card):ℝ)*((4/5:ℝ)*fee w A) := by
  apply (sum_le_sum (s:=univ) (fun i _ => charge w A i)).trans
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,nsmul_eq_mul]
  have v : 10*((stationary w).card:ℝ) + 100*(bad w A).card ≤
      7*(Fintype.card X:ℝ) - 8*A.card := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 10*(stationary w).card + 100*(bad w A).card + 8*A.card ≤
      7*Fintype.card X by have := fewBad w A;omega)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,
    Nat.cast_sub (show A.card ≤ Fintype.card X by omega)]
  linarith only [mul_le_mul_of_nonneg_right v (feePos w A).le]

omit [Fintype X] in
theorem insertRelabel (h : Perm X) (A : Finset X) (a : X) :
    (insert a A).map h.toEmbedding = insert (h a) (A.map h.toEmbedding) := map_insert _ _ _

omit [Fintype X] in
theorem insertion {A : Finset X} {a b : X} (ha : a ∉ A) (hb : b ∉ A) (h : Perm X) :
    (insert a A).map (h * swap a b).toEmbedding =
      insert (h b) (A.map h.toEmbedding) := by
  rw [insertRelabel,Perm.mul_apply,swap_apply_left]
  congr 1
  rw [map_eq_image,map_eq_image]
  apply image_congr
  intro i hi
  change h (swap a b i) = h i
  rw [swap_apply_of_ne_of_ne (show i ≠ a from fun e => ha (e ▸ hi))
    (show i ≠ b from fun e => hb (e ▸ hi))]

end Ten.Reload
end

/-!
## Exponential decay under uniform relabelling

Exposing one additional sampled point costs at most 4/5 in expectation.
Only a bound for the number of fixed letters of w is needed.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {X : Type*} [Fintype X] (w : Perm X)

def walkFee (A : Finset X) := ∑ g : Perm X, fee w (A.map g.toEmbedding)

theorem sameSum {A : Finset X} {a b : X} (ha : a ∉ A) (hb : b ∉ A) :
    walkFee w (insert a A) =
      ∑ g : Perm X, fee w (insert (g b) (A.map g.toEmbedding)) := by
  symm
  refine Fintype.sum_equiv (Equiv.mulRight (swap a b)) _ _ fun h => ?_
  exact congrArg (fee w) (insertion ha hb h).symm

theorem feeStep {A : Finset X} {a : X} (ha : a ∉ A)
    (move : 10*(stationary w).card ≤ 6*Fintype.card X)
    (small : 1000*A.card ≤ Fintype.card X) :
    walkFee w (insert a A) ≤ (4/5:ℝ) * walkFee w A := by
  have pos : 0 < ((univ \ A).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_sdiff.mpr ⟨mem_univ _,ha⟩⟩)
  apply le_of_mul_le_mul_left _ pos
  have e : ((univ \ A).card:ℝ) * walkFee w (insert a A) =
      ∑ g : Perm X, ∑ b ∈ univ \ A, fee w (insert (g b) (A.map g.toEmbedding)) := by
    rw [sum_comm]
    refine Eq.trans ?_ (sum_congr rfl (f:=fun _ => walkFee w (insert a A)) ?_)
    · rw [sum_const,nsmul_eq_mul]
    · exact fun b hb => sameSum w ha (mem_sdiff.mp hb).2
  rw [e,walkFee,mul_sum,mul_sum]
  apply sum_le_sum
  intro g _
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => (feePos w _).le))
  have u := feeSum w (A.map g.toEmbedding) move (by rwa [card_map])
  rw [card_sdiff_of_subset (subset_univ _),card_map] at u
  rw [card_sdiff_of_subset (subset_univ _)]
  exact (Equiv.sum_comp g (fun i => fee w (insert i (A.map g.toEmbedding)))).trans_le u

theorem geometric (A : Finset X)
    (move : 10*(stationary w).card ≤ 6*Fintype.card X)
    (small : 1000*A.card ≤ Fintype.card X) :
    walkFee w A ≤ (Fintype.card (Perm X):ℝ) * (4/5:ℝ)^A.card := by
  induction A using Finset.induction_on with
  | empty => simp [walkFee,fee,leaving]
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha] at small ⊢
    have h : 1000*A.card ≤ Fintype.card X := by omega
    apply (feeStep w ha move h).trans
    refine (mul_le_mul_of_nonneg_left (ih h) (by norm_num : (0:ℝ) ≤ 4/5)).trans_eq ?_
    rw [pow_succ',mul_left_comm]

end Ten.Reload
end

/-!
## Averaging over the pointwise stabilizer of one tuple
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X : Type*} [Fintype I] [Fintype X]

def pin (x : I ↪ X) := univ.filter fun g : Perm X => act g x = x

def masked (x : I ↪ X) (f : Row I X) (y : I ↪ X) :=
  ∑ h ∈ pin x, f (act h.symm y)

theorem pinPos (x : I ↪ X) : 0 < ((pin x).card:ℝ) := by
  have a : 1 ∈ pin x := mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨_,a⟩)

theorem pureMasked {x : I ↪ X} {f : Row I X} (hf : Pure f) : Pure (masked x f) := by
  intro i u h
  simp only [masked,sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun g _ => hf.relabel g.symm i u h

theorem stableMasked (x : I ↪ X) (f : Row I X) :
    Stable (univ.map x) (masked x f) := by
  intro a b ha hb y
  let p := swap a b
  have h : act p x = x := by
    refine Function.Embedding.ext fun i => ?_
    exact swap_apply_of_ne_of_ne (fun e => ha (mem_map.mpr ⟨_,mem_univ i,e⟩))
      (fun e => hb (mem_map.mpr ⟨_,mem_univ i,e⟩))
  have e (g : Perm X) : act (p*g) x = x ↔ act g x = x :=
    ⟨fun e => (act p).injective (e.trans h.symm),fun e => by rw [actProd,e,h]⟩
  simp only [masked,pin,sum_filter]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ fun g => ?_
  change _ = (if act (p*g) x = x then f (act (p*g).symm (act p y)) else 0)
  simp only [e,unact]

theorem maskedBound (small : 12*Fintype.card I ≤ Fintype.card X)
    (x : I ↪ X) {f : Row I X} (hf : Pure f)
    {M : ℝ} (hm : 0 ≤ M) (bound : ∀ y, |f y| ≤ M) (y : I ↪ X) :
    |masked x f y| ≤ (1/10:ℝ)^(out (univ.map x) y) * ((pin x).card*M) := by
  refine stableTenth (pureMasked hf) (stableMasked x f) (by rw [card_map,card_univ];omega)
    (by positivity) ?_ y
  intro z
  unfold masked
  calc
    _ ≤ ∑ h ∈ pin x, |f (act h.symm z)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ pin x, M := sum_le_sum fun _ _ => bound _
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Ten.Reload
end

/-!
## Uniform conjugacy on a harmonic layer

For a permutation moving at least two fifths of the letters, the
uniform conjugacy operator contracts a harmonic row of length s by
(4/5)^s in supremum norm when 1000 s ≤ n.
-/

open Equiv Finset Ten.Harmonic
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {I X : Type*} [Fintype I] [Fintype X]

def relabel (g w : Perm X) (x : I ↪ X) :=
  act g.symm (act w (act g x))

omit [Fintype X] in
theorem outsideImage (x : I ↪ X) (w g : Perm X) :
    out (univ.map x) (relabel g w x) =
      (leaving w ((univ.map x).map g.toEmbedding)).card := by
  rw [leaving,filter_map,card_map,filter_map,card_map]
  unfold out
  congr 1
  apply filter_congr
  intro i _
  simp only [Function.comp_apply,mem_map_equiv]
  rfl

theorem relabelPin (x : I ↪ X) {h : Perm X} (hh : h ∈ pin x) (w g : Perm X) :
    relabel (g*h) w x = act h.symm (relabel g w x) := by
  have e : act h x = x := (mem_filter.mp hh).2
  rw [relabel,actProd g h,e]
  rfl

theorem relabelSum (x : I ↪ X) (f : Row I X) (w : Perm X) :
    (pin x).card * ∑ g, f (relabel g w x) =
      ∑ g, masked x f (relabel g w x) := by
  unfold masked
  rw [sum_comm]
  have e (h : Perm X) (hh : h ∈ pin x) :
      ∑ g, f (relabel g w x) = ∑ g, f (act h.symm (relabel g w x)) := by
    symm
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g =>
      congrArg f (relabelPin x hh w g).symm
  refine Eq.trans ?_ (sum_congr rfl (f:=fun _ => ∑ g, f (relabel g w x)) e)
  rw [sum_const,nsmul_eq_mul]

theorem supConjugacy (w : Perm X) (move : 10*(stationary w).card ≤ 6*Fintype.card X)
    (small : 1000*Fintype.card I ≤ Fintype.card X)
    (x : I ↪ X) {f : Row I X} (hf : Pure f)
    {M : ℝ} (hm : 0 ≤ M) (bound : ∀ y, |f y| ≤ M) :
    |∑ g, f (relabel g w x)| ≤
      (Fintype.card (Perm X):ℝ)*(4/5:ℝ)^(Fintype.card I)*M := by
  have step (g : Perm X) :
      |masked x f (relabel g w x)| ≤
        fee w ((univ.map x).map g.toEmbedding) * ((pin x).card*M) := by
    rw [fee,← outsideImage]
    exact maskedBound (by omega) _ hf hm bound _
  have decay := geometric w (univ.map x) move (by rwa [card_map,card_univ])
  rw [card_map,card_univ] at decay
  apply le_of_mul_le_mul_left _ (pinPos x)
  rw [← abs_of_pos (pinPos x),← abs_mul,abs_of_pos (pinPos x),relabelSum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun g _ => step g)).trans ?_)
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right decay (by positivity : 0 ≤ ((pin x).card:ℝ)*M)).trans_eq
    (by ring)

end Ten.Reload
end

#print axioms Ten.Reload.addFee
#print axioms Ten.Reload.decFee
#print axioms Ten.Reload.feeSum
#print axioms Ten.Reload.geometric
#print axioms Ten.Reload.maskedBound
#print axioms Ten.Reload.supConjugacy
