import Six.MomentWideArrow
import Reduction.ReadArrowUniform
import Reduction.Covariance
import Reduction.Tails
import Reduction.ReadPlainSigned

/-!
# The uniform square estimate in the final marker bound

Paper lines 1206–1216 and 1560–1565. On an alphabet of b letters harmonicity
costs at most b−q substitutions because each nonzero term retains an injective
q-tuple. We bound the covariance by its absolute row sums.
-/

noncomputable section
open Finset Real Babai Babai.Alt Babai.Alt.Reading Babai.Deletion
open scoped Classical
namespace Six.MomentSquare

variable {n p q k b : ℕ} {B C : Finset (A n)} {ν : Law C} {u : Tuples n q → ℝ}

private theorem signed {I : Type} [Fintype I] (a : Bool → Fin q → I)
    (hu : Harmonic u) (norm : energy u ≤ 1) (h : Incidence.covers a)
    (hi : Fintype.card I ≤ 2*q) :
    |∑ x : I ↪ Fin n, Incidence.form a u x| ≤ (2*(q:ℝ)+1)^(Fintype.card I-q) := by
  generalize hd : Fintype.card I = d at hi ⊢
  induction d generalizing I with
  | zero =>
    have no := Fintype.card_eq_zero_iff.mp hd
    simpa using Plain.regular a (fun i => isEmptyElim i) norm
  | succ d ih =>
    by_cases good : ∀ i, 2 ≤ ∑ j, bit (i ∈ Incidence.letters a j)
    · exact (Plain.regular a good norm).trans (one_le_pow₀ (by simp))
    obtain ⟨i,j,hit,uniq⟩ := Incidence.singleton a h good
    have sz : Fintype.card (Rest i) = d := by
      unfold Rest
      rw [Fintype.card_subtype_compl (fun x => x = i),hd]
      simp
    by_cases inj : Function.Injective (a (!j))
    · have hi' (k : Fin q) : a (!j) k ≠ i := fun he => uniq (!j) (by cases j <;> decide)
        ((Incidence.mem_letters _ _ _).mpr ⟨k,he⟩)
      let e : Fin q ↪ Rest i := ⟨fun k => ⟨a (!j) k,hi' k⟩,
        fun _ _ h => inj (congrArg Subtype.val h)⟩
      have fit : q ≤ d := by simpa only [Fintype.card_fin,sz] using
        Fintype.card_le_of_injective e e.injective
      rw [Deletion.remove i (Incidence.form a u) (Incidence.cancel a i hu hit uniq), abs_neg]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have part (r : Rest i) (_ : r ∈ univ) :
          |∑ x : Rest i ↪ Fin n, Incidence.form a u (x ∘ put i id r)| ≤ (2*(q:ℝ)+1)^(d-q) :=
        ih (fun j => put i id r ∘ a j) (Incidence.collapse a i h r) sz (by omega)
      refine (sum_le_sum part).trans ?_
      rw [sum_const,nsmul_eq_mul,card_univ,sz,
        show d+1-q = d-q+1 by omega,pow_succ']
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show d ≤ 2*q+1 by omega)) (by positivity)
    have vanish (x : I ↪ Fin n) : Incidence.form a u x = 0 :=
      prod_eq_zero (mem_univ (!j)) (padded_bad _ _ (fun h => inj (Function.Injective.of_comp h)))
    simp only [vanish,sum_const_zero,abs_zero]
    positivity

theorem tensor_estimate {s : Shape q b} (hs : Full s)
    (hu : Harmonic u) (norm : energy u ≤ 1) (hb : b ≤ 2*q) :
    |∑ z, tensor s u z| ≤ (2*(q:ℝ)+1)^(b-q) := by
  let a (j : Bool) (m : Fin q) := if j then s.1 m else s.2 m
  have cov : Incidence.covers a := by
    intro x
    rcases hs x with ⟨m,t⟩ | ⟨m,t⟩
    · exact ⟨true,(Incidence.mem_letters _ _ _).mpr ⟨m,t⟩⟩
    · exact ⟨false,(Incidence.mem_letters _ _ _).mpr ⟨m,t⟩⟩
  have e (z : Tuples n b) : tensor s u z = Incidence.form a u z := by
    rw [Incidence.form,Fintype.prod_bool]
    unfold tensor
    simp_rw [← padded_at u]
    rfl
  simp_rw [e]
  simpa only [Fintype.card_fin] using signed a hu norm cov (by simpa)


open Six.MomentWideArrow

private def w (x : Tuples n q) (a : Fin n) : ℝ :=
  if a ∈ univ.image x then 1 else (2*(q:ℝ)+1)/n

private lemma wpos (x : Tuples n q) (a : Fin n) : 0 ≤ w x a := by
  unfold w
  split <;> positivity

private lemma product {s : Shape q b} (hs : Full s) (z : Tuples n b) :
    (∏ j, w (face s.1 z) (face s.2 z j)) = ((2*(q:ℝ)+1)/n)^(b-q) := by
  let x := face s.1 z
  let y := face s.2 z
  have hx : (univ.image x).card = q := by simp [card_image_of_injective _ x.injective]
  have eq : univ.image y ∪ univ.image x = univ.image z := by
    ext a
    simp only [mem_image,mem_union,mem_univ,true_and]
    constructor
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨s.2 i,rfl⟩
      · exact ⟨s.1 i,rfl⟩
    rintro ⟨i,rfl⟩
    rcases hs i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact Or.inr ⟨j,rfl⟩
    · exact Or.inl ⟨j,rfl⟩
  have eq' : ((univ.image y) \ univ.image x).card = b-q := by
    have e := card_union_of_disjoint (sdiff_disjoint (s:=univ.image x) (t:=univ.image y))
    rw [sdiff_union_self_eq_union,eq,card_image_of_injective _ z.injective,card_univ,
      Fintype.card_fin,hx] at e
    omega
  rw [← eq', ← prod_image (f:=w x) y.injective.injOn,sdiff_eq_filter,
    ← prod_const,prod_filter]
  exact prod_congr rfl fun a _ => by unfold w; rw [ite_not]

private lemma total (hn : 1 ≤ n) (x : Tuples n q) :
    (∑ y : Tuples n q, ∏ j, w x (y j)) ≤ (3*(q:ℝ)+1)^q := by
  refine (Tails.sum_embedded (f:=fun y => ∏ j : Fin q, w x (y j))
    (fun y => prod_nonneg fun j _ => wpos _ _)).trans ?_
  rw [← Fintype.sum_pow]
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ => wpos _ _) ?_ _
  have ha (a : Fin n) : w x a ≤ bit (a ∈ univ.image x) + (2*(q:ℝ)+1)/n := by
    unfold w bit
    split <;> simp
    positivity
  refine (sum_le_sum (fun a _ => ha a)).trans ?_
  rw [sum_add_distrib,bit_sum,show univ.filter (fun a => a ∈ univ.image x) = univ.image x by
       ext; simp,card_image_of_injective _ x.injective,sum_const,nsmul_eq_mul,
       card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [mul_div_cancel₀ _ hn'.ne']
  linarith

private lemma number (size : Scale n p q) (hq : 1 ≤ q) :
    2 / (n:ℝ)^q * (3*(q:ℝ)+1)^q ≤ (n:ℝ)^(-0.9837*(q:ℝ)) := by
  have q1 : 1 ≤ (q:ℝ) := Nat.one_le_cast.mpr hq
  have n1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr size.hn
  have np := zero_lt_one.trans_le n1
  have e : 2*(3*(q:ℝ)+1) ≤ (n:ℝ)^(0.0163:ℝ) := by
    have t := mul_le_mul size.large size.length (Nat.cast_nonneg q) (by positivity)
    rw [← Real.rpow_add np] at t
    exact (show 2*(3*(q:ℝ)+1) ≤ 10*q by linarith).trans
      (t.trans (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)))
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.ne_of_gt hq)) (by positivity)) (by positivity)).trans ?_
  rw [← mul_pow]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) e _) (by positivity)).trans_eq ?_
  rw [← Real.rpow_mul_natCast np.le, ← Real.rpow_natCast (n:ℝ) q,← Real.rpow_sub np]
  congr 1
  ring



private lemma operator {X : Type} [Fintype X] {K : X × X → ℝ} {c : ℝ} {g : X → ℝ}
    (sym : ∀ x y, K (x,y) = K (y,x)) (row : ∀ x, ∑ y, |K (x,y)| ≤ c)
    (norm : energy g ≤ 1) (hc : 0 ≤ c) :
    pairing K (squareVec g) ≤ c := by
  have aux : (∑ x, ∑ y, |K (x,y)| * g x ^ 2) ≤ c := by
    simp_rw [← sum_mul]
    exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (row x) (sq_nonneg _)).trans
      (by rw [← mul_sum]; exact mul_le_of_le_one_right hc norm)
  have aux' : (∑ x, ∑ y, |K (x,y)| * g y ^ 2) ≤ c := by
    rw [sum_comm]
    convert aux using 3
    rw [sym]
  refine (pairing_abs K (squareVec g)).trans ?_
  rw [Fintype.sum_prod_type]
  have t (x y : X) : |K (x,y)| * |squareVec g (x,y)| ≤
      (|K (x,y)| * g x ^ 2 + |K (x,y)| * g y ^ 2) / 2 := by
    rw [← mul_add,mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simp only [squareVec,abs_mul]
    nlinarith only [sq_nonneg (|g x| - |g y|), sq_abs (g x),sq_abs (g y)]
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => t x y).trans ?_
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  simp_rw [← sum_mul] at aux
  linarith only [aux,aux']

theorem uniform (size : Scale n p q)
    (exacts : ∀ m ≤ 2*k, ν.Mixes (Tuples n m) 0) (big : 4*k ≤ n)
    (P R : Tuples n p) (room : p+2*q ≤ k) (hq : 1 ≤ q)
    (hu : Harmonic u) (norm : energy u ≤ 1) (off : Avoids P u)
    (g : Tuples n q → ℝ) (gn : energy g ≤ 1) :
    ν.mean (fun v => bit (v • R = P) * pairing (fun z => u (v • z)) g ^ 2) ≤
      ν.prob (fun v => v • R = P) * (n:ℝ)^(-0.9837*(q:ℝ)) := by
  let K (x : Tuples n q × Tuples n q) :=
    ν.mean fun v => bit (v • R = P) * squareVec (fun z => u (v • z)) x
  let a := ν.prob (fun v => v • R = P)
  have ha : 0 ≤ a := ν.lower _ 0 fun _ _ => bit_pos _
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr size.hn
  have ent (x y : Tuples n q) :
      |K (x,y)| ≤ a * (2 / (n:ℝ)^q) * ∏ j, w x (y j) := by
    obtain ⟨b,hb,s,hs,z,hz⟩ := shape_exists x y
    obtain ⟨lo,hi⟩ := mem_Icc.mp hb
    have full : Full s := (mem_filter.mp hs).2
    have eq := Reading.Arrow.uniform exacts big P R z (tensor s u) (off.tensor full) (by omega)
    rw [← show (pairAt s z).1 = x from congrArg Prod.fst hz,
        ← show (pairAt s z).2 = y from congrArg Prod.snd hz]
    change |K (pairAt s z)| ≤ a * (2/(n:ℝ)^q) * ∏ j, w (face s.1 z) (face s.2 z j)
    rw [product full z,mul_assoc]
    refine eq.trans (mul_le_mul_of_nonneg_left ?_ ha)
    have den := slot_bound size (show b ≤ 4*q by omega)
    refine (div_le_div₀ (by positivity) (tensor_estimate full hu norm hi) (by positivity) den).trans_eq ?_
    rw [div_pow,show (n:ℝ)^b = (n:ℝ)^q * (n:ℝ)^(b-q) by rw [← pow_add,Nat.add_sub_of_le lo]]
    ring
  rw [weighted_square]
  change pairing K (squareVec g) ≤ a * _
  refine operator (fun x y => ν.congr fun v _ => by simp only [squareVec,mul_comm]) ?_ gn
    (mul_nonneg ha (by positivity))
  intro x
  refine (sum_le_sum fun y _ => ent x y).trans ?_
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (total size.hn x) (by positivity)).trans (number size hq)) ha

#print axioms uniform
end Six.MomentSquare
end
