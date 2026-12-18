import Reduction.Queries

noncomputable section -- Babai.Bernoulli
/-! Biased characters on the discrete cube. Conditioning an independent
nested pair on its two sizes will yield the desired fixed-size comparison. -/

open Real Finset
namespace Babai
namespace Cube
open Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {p q t x y : ℝ} {n k d a b : ℕ}

structure Bias (p : ℝ) : Prop where
  pos : 0 < p
  top : p < 1

def sd (p : ℝ) := √(p*(1-p))
def corr (p q : ℝ) := sd p * sd q / (q*(1-p))
def atom (p : ℝ) (A : Finset α) (i : α) := if i ∈ A then p else 1-p
def sign (p : ℝ) (A : Finset α) (i : α) := (bit (i ∈ A) - p) / sd p
def weight (p : ℝ) (A : Finset α) := ∏ i, atom p A i
def char (p : ℝ) (I A : Finset α) := ∏ i ∈ I, sign p A i

lemma Bias.neg (h : Bias p) : 0 < 1-p := sub_pos.mpr h.top
lemma Bias.spos (h : Bias p) : 0 < sd p := sqrt_pos.mpr (mul_pos h.pos h.neg)
lemma Bias.sq (h : Bias p) : sd p ^ 2 = p*(1-p) := sq_sqrt (mul_pos h.pos h.neg).le
lemma Bias.cpos (h : Bias p) (j : Bias q) : 0 < corr p q :=
  div_pos (mul_pos h.spos j.spos) (mul_pos j.pos h.neg)

lemma Bias.csq (h : Bias p) (j : Bias q) :
    corr p q ^ 2 = p/q * ((1-q)/(1-p)) := by
  rw [corr,div_pow,mul_pow,h.sq,j.sq]
  have a := h.neg.ne'
  have b := j.pos.ne'
  field_simp

lemma Bias.cself (h : Bias p) : corr p p = 1 := by
  rw [corr,← _root_.sq,h.sq,div_self (mul_pos h.pos h.neg).ne']

lemma weight_pos (h : Bias p) (A : Finset α) : 0 < weight p A :=
  prod_pos fun _ _ => by unfold atom;split;exact h.pos;exact h.neg

lemma weight_eq (p : ℝ) (A : Finset α) :
    weight p A = p^A.card * (1-p)^(Fintype.card α-A.card) := by
  rw [weight,← prod_sdiff (subset_univ A),mul_comm]
  have a : ∏ i ∈ A, atom p A i = p^A.card :=
    (prod_congr rfl fun _ hi => ite_eq_left hi).trans (prod_const _)
  have b : ∏ i ∈ univ \ A, atom p A i = (1-p)^(univ \ A).card :=
    (prod_congr rfl fun _ hi => ite_eq_right (mem_sdiff.mp hi).2).trans (prod_const _)
  rw [a,b,card_sdiff_of_subset (subset_univ _),card_univ]

lemma weight_total (p : ℝ) : ∑ A : Finset α, weight p A = 1 := by
  have a := prod_add (fun _ : α => p) (fun _ => 1-p) univ
  rw [powerset_univ] at a
  simpa only [add_sub_cancel,prod_const,one_pow,card_sdiff_of_subset
    (subset_univ _),card_univ,weight_eq] using a.symm

end Cube
end Babai
end

noncomputable section -- Babai.NestedKernel
/-! The two configurations are nested one coordinate at a time. -/
open Real Finset
namespace Babai
namespace Cube
open Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {p q t x y : ℝ} {n k d a b : ℕ}

def link (p q : ℝ) (A B : Finset α) (i : α) :=
  if i ∈ B then (if i ∈ A then p else q-p) else (if i ∈ A then 0 else 1-q)

def joint (p q : ℝ) (A B : Finset α) := ∏ i, link p q A B i

omit [Fintype α] in
lemma link_eq (h : Bias p) (j : Bias q) (A B : Finset α) (i : α) :
    link p q A B i = atom p A i * atom q B i *
      (1 + corr p q * sign p A i * sign q B i) := by
  have hp := h.spos.ne'
  have hq := j.spos.ne'
  have a := h.neg.ne'
  have b := j.pos.ne'
  by_cases hi : i ∈ A <;> by_cases hj : i ∈ B <;>
    simp only [link,atom,corr,sign,bit,hi,hj,↓reduceIte] <;> field_simp <;> ring

lemma joint_eq (h : Bias p) (j : Bias q) (A B : Finset α) :
    joint p q A B = weight p A * weight q B *
      ∑ I : Finset α, corr p q ^ I.card * char p I A * char q I B := by
  unfold joint
  simp_rw [link_eq h j]
  rw [prod_mul_distrib,prod_mul_distrib,prod_one_add,powerset_univ]
  simp only [prod_mul_distrib,prod_const,weight,char]

lemma joint_zero {A B : Finset α} (h : ¬ A ⊆ B) : joint p q A B = 0 := by
  obtain ⟨i,ha,hb⟩ := not_subset.mp h
  exact prod_eq_zero (mem_univ i) (by simp [link,ha,hb])

lemma joint_nested {A B : Finset α} (h : A ⊆ B) :
    joint p q A B = p^A.card * (q-p)^(B.card-A.card) * (1-q)^(Fintype.card α-B.card) := by
  rw [joint,← prod_sdiff (subset_univ B),← prod_sdiff (f:=link p q A B) h]
  have e : ∏ i ∈ A, link p q A B i = p^A.card :=
    (prod_congr rfl fun _ hi => by rw [link,ite_eq_left (h hi),ite_eq_left hi]).trans (prod_const _)
  have f : ∏ i ∈ B \ A, link p q A B i = (q-p)^(B \ A).card :=
    (prod_congr rfl fun _ hi => by
      rw [link,ite_eq_left (mem_sdiff.mp hi).1,ite_eq_right (mem_sdiff.mp hi).2]).trans (prod_const _)
  have g : ∏ i ∈ univ \ B, link p q A B i = (1-q)^(univ \ B).card :=
    (prod_congr rfl fun _ hi => by
      rw [link,ite_eq_right (mem_sdiff.mp hi).2,ite_eq_right (mt (@h _) (mem_sdiff.mp hi).2)]).trans
        (prod_const _)
  rw [e,f,g,card_sdiff_of_subset h,card_sdiff_of_subset (subset_univ _),card_univ]
  ring

lemma joint_self (p : ℝ) (A B : Finset α) :
    joint p p A B = if A = B then weight p A else 0 := by
  by_cases h : A = B
  · subst B
    rw [ite_eq_left rfl]
    exact prod_congr rfl fun i _ => by by_cases hi : i ∈ A <;> simp [link,atom,hi]
  rw [ite_eq_right h]
  by_cases hb : A ⊆ B
  · rw [joint_nested hb,sub_self,zero_pow (Nat.sub_pos_of_lt
      (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hb,h⟩))).ne',mul_zero,zero_mul]
  exact joint_zero hb

end Cube
end Babai
end

noncomputable section -- Babai.CubeDual
/-! Parseval and the diagonal expansion of the two-sided expectation. -/
open Real Finset
namespace Babai
namespace Cube
open Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {p q t x y : ℝ} {n k d a b : ℕ}

def coeff (p : ℝ) (f : Finset α → ℝ) (I : Finset α) :=
  ∑ A, weight p A * (char p I A * f A)

def cross (p q : ℝ) (f g : Finset α → ℝ) :=
  ∑ A, ∑ B, joint p q A B * f A * g B

lemma expand (h : Bias p) (j : Bias q) (f g : Finset α → ℝ) :
    cross p q f g = ∑ I, corr p q ^ I.card * coeff p f I * coeff q g I := by
  unfold cross
  let K (A B I : Finset α) := weight p A * weight q B *
    (corr p q ^ I.card * char p I A * char q I B) * f A * g B
  have e (A B : Finset α) : joint p q A B * f A * g B = ∑ I, K A B I := by
    rw [joint_eq h j,mul_sum,sum_mul,sum_mul]
  simp_rw [e]
  rw [show ∑ A, ∑ B, ∑ I, K A B I = ∑ I, ∑ A, ∑ B, K A B I by
    rw [sum_comm (f:=fun I A => ∑ B, K A B I)]
    exact sum_congr rfl fun _ _ => sum_comm]
  apply sum_congr rfl
  intro I _
  rw [coeff,coeff,mul_sum _ _ (corr p q ^ I.card),sum_mul]
  apply sum_congr rfl
  intro A _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by unfold K;ring

theorem parseval (h : Bias p) (f : Finset α → ℝ) :
    ∑ I, coeff p f I ^ 2 = ∑ A, weight p A * f A ^ 2 := by
  have e := expand h h f f
  simp only [h.cself,one_pow,one_mul,← sq] at e
  rw [← e,cross]
  apply sum_congr rfl
  intro A _
  simp [joint_self,ite_mul,sq,mul_assoc]

lemma energy (h : Bias p) {f : Finset α → ℝ} (hf : ∀ A, |f A| ≤ x) :
    ∑ I, coeff p f I ^ 2 ≤ x^2 := by
  rw [parseval h]
  have e (A : Finset α) (_ : A ∈ univ) : weight p A * f A ^ 2 ≤ weight p A * x^2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hf A).trans (le_abs_self x))) (weight_pos h A).le
  exact (sum_le_sum e).trans_eq (by rw [← sum_mul,weight_total,one_mul])

end Cube
end Babai
end

noncomputable section -- Babai.Noise
/-! All high degrees contract at once. The low-degree cost can be charged
to either of the functions in the bilinear form. -/
open Real Finset
namespace Babai
namespace Cube
open Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {p q t x y : ℝ} {n k d a b : ℕ}

omit [DecidableEq α] in
lemma low_count (hn : 1 ≤ Fintype.card α) (d : ℕ) :
    ∑ I : Finset α, bit (I.card < d) ≤ (Fintype.card α+1:ℝ)*(Fintype.card α:ℝ)^d := by
  have e := sum_powerset_apply_card (x:=(univ : Finset α)) (fun i => bit (i < d))
  rw [powerset_univ,card_univ] at e
  rw [e]
  refine le_trans (sum_le_card_nsmul _ _ ((Fintype.card α:ℝ)^d) ?_) ?_
  · intro i _
    rw [nsmul_eq_mul]
    by_cases hi : i < d
    · rw [bit_yes hi,mul_one]
      exact_mod_cast (Nat.choose_le_pow (Fintype.card α) i).trans (Nat.pow_le_pow_right hn hi.le)
    rw [bit_no hi,mul_zero];positivity
  rw [nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]

lemma coeff_le (h : Bias p) {f : Finset α → ℝ}
    (hf : ∀ A, |f A| ≤ x) (I : Finset α) : |coeff p f I| ≤ x := by
  apply le_of_sq_le_sq _ ((abs_nonneg _).trans (hf ∅))
  rw [sq_abs]
  exact (single_le_sum (f:=fun J => coeff p f J ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ I)).trans (energy h hf)

lemma product_energy (h : Bias p) (j : Bias q)
    {f g : Finset α → ℝ} (hf : ∀ A, |f A| ≤ x) (hg : ∀ A, |g A| ≤ y) :
    ∑ I, |coeff p f I * coeff q g I| ≤ x*y := by
  simp_rw [abs_mul]
  apply le_of_sq_le_sq _ (mul_nonneg ((abs_nonneg _).trans (hf ∅)) ((abs_nonneg _).trans (hg ∅)))
  rw [mul_pow]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  simp only [sq_abs]
  exact mul_le_mul (energy h hf) (energy j hg) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem noise (hn : 1 ≤ Fintype.card α) (h : Bias p) (j : Bias q) (c : corr p q ≤ 1)
    {f g : Finset α → ℝ} (hf : ∀ A, |f A| ≤ x) (hg : ∀ A, |g A| ≤ y)
    (ht : 0 ≤ t) (low : ∀ I : Finset α, I.card < d → |coeff p f I * coeff q g I| ≤ t) :
    |cross p q f g| ≤ t*((Fintype.card α+1:ℝ)*(Fintype.card α:ℝ)^d) +
      corr p q ^ d * (x*y) := by
  have cp := (h.cpos j).le
  rw [expand h j]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have a (I : Finset α) (_ : I ∈ univ) :
      |corr p q ^ I.card * coeff p f I * coeff q g I| ≤
      t * bit (I.card < d) + corr p q ^ d * |coeff p f I * coeff q g I| := by
    rw [mul_assoc,abs_mul,abs_of_nonneg (pow_nonneg cp _)]
    by_cases hi : I.card < d
    · rw [bit_yes hi,mul_one]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ cp c)).trans
        ((low I hi).trans (le_add_of_nonneg_right (by positivity)))
    rw [bit_no hi,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one cp c (le_of_not_gt hi)) (abs_nonneg _)
  apply (sum_le_sum a).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (low_count hn d) ht)
    (mul_le_mul_of_nonneg_left (product_energy h j hf hg) (pow_nonneg cp _))

end Cube
end Babai
end

noncomputable section -- Babai.SliceMass
/-! The mode of a binomial law with integral mean carries mass at least
one over the number of possible outcomes. -/
open Real Finset
namespace Babai
namespace Cube
open Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {p q t x y : ℝ} {n k d a b : ℕ}

def mass (n : ℕ) (p : ℝ) (i : ℕ) := n.choose i * p^i * (1-p)^(n-i)

lemma bin_total (n : ℕ) (p : ℝ) : ∑ i ∈ range (n+1), mass n p i = 1 := by
  have a := weight_total (α:=Fin n) p
  simp only [weight_eq,Fintype.card_fin] at a
  have e := sum_powerset_apply_card (x:=(univ : Finset (Fin n)))
    (fun i => p^i * (1-p)^(n-i))
  rw [powerset_univ,card_univ,Fintype.card_fin,a] at e
  simpa only [mass,mul_assoc,nsmul_eq_mul] using e.symm

lemma probability (ha : 0 < a) (han : a < n) : Bias ((a:ℝ)/n) := by
  have hn := ha.trans han
  exact ⟨by positivity,(div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr han)⟩

lemma ratio (hi : k < n) :
    mass n p (k+1) * (((k:ℝ)+1)*(1-p)) = mass n p k * (((n:ℝ)-k)*p) := by
  have a := Nat.choose_succ_right_eq n k
  have h : (n.choose (k+1):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*((n:ℝ)-k) := by
    rw [← Nat.cast_sub hi.le]
    exact_mod_cast a
  unfold mass
  rw [show n-k = n-(k+1)+1 by omega,pow_succ,pow_succ]
  linarith only [congrArg (fun q : ℝ => q * p^k * p * (1-p)^(n-(k+1)) * (1-p)) h]

lemma rising (hp : Bias p) (e : (n:ℝ)*p = a) (hi : k < a) (han : a ≤ n) :
    mass n p k ≤ mass n p (k+1) := by
  have c := hp.neg
  have f := hp.pos
  have h : (k:ℝ)+1 ≤ a := by exact_mod_cast hi
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((k:ℝ)+1)*(1-p))
  rw [ratio (hi.trans_le han)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by unfold mass;positivity)

lemma falling (hp : Bias p) (e : (n:ℝ)*p = a) (hi : a ≤ k) (hk : k < n) :
    mass n p (k+1) ≤ mass n p k := by
  have c := hp.neg
  have f := hp.pos
  have h : (a:ℝ) ≤ k := Nat.cast_le.mpr hi
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((k:ℝ)+1)*(1-p))
  rw [ratio hk]
  exact mul_le_mul_of_nonneg_left (by linarith) (by unfold mass;positivity)

theorem mode_bound (ha : 0 < a) (han : a < n) :
    1 ≤ ((n:ℝ)+1)*mass n ((a:ℝ)/n) a := by
  let p := (a:ℝ)/n
  have hp := probability ha han
  have e : (n:ℝ)*p = a := mul_div_cancel₀ _ (Nat.cast_pos.mpr (ha.trans han)).ne'
  have a₁ {i j : ℕ} (h : i ≤ j) (hj : j ≤ a) : mass n p i ≤ mass n p j := by
    induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih => exact (ih (by omega)).trans (rising hp e hj han.le)
  have a₂ {i : ℕ} (h : a ≤ i) (hi : i ≤ n) : mass n p i ≤ mass n p a := by
    induction i,h using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih => exact (falling hp e h hi).trans (ih (by omega))
  have b (i : ℕ) (hi : i ∈ range (n+1)) : mass n p i ≤ mass n p a :=
    (le_total i a).elim (fun h => a₁ h le_rfl) (fun h => a₂ h (Nat.le_of_lt_succ (mem_range.mp hi)))
  simpa only [bin_total,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one] using
    sum_le_card_nsmul _ _ _ b

end Cube
end Babai
end

noncomputable section -- Babai.Layers
/-! Uniform distributions on nested subsets in either order. -/

open Real Finset
namespace Babai
namespace Cube
open Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {p q t x y : ℝ} {n k d a b : ℕ}

def avg {T : Type*} (S : Finset T) (f : T → ℝ) := (S.card:ℝ)⁻¹ * ∑ x ∈ S, f x

lemma as_law {T : Type*} {S : Finset T} (h : S.Nonempty) (f : T → ℝ) :
    avg S f = (Law.uniform h).mean f := rfl

abbrev layer (α : Type*) [Fintype α] (a : ℕ) := powersetCard a (univ : Finset α)

def above (b : ℕ) (A : Finset α) := (layer α b).filter (fun B => A ⊆ B)

omit [DecidableEq α] in
@[simp] lemma layer_mem {A : Finset α} : A ∈ layer α a ↔ A.card = a := by
  simp [layer,mem_powersetCard]

lemma layer_size (α : Type*) [Fintype α] (a : ℕ) :
    (layer α a).card = (Fintype.card α).choose a := by rw [layer,card_powersetCard,card_univ]

@[simp] lemma above_mem {A B : Finset α} : B ∈ above b A ↔ B.card = b ∧ A ⊆ B := by
  simp [above]

lemma above_size (A : Finset α) (h : A.card ≤ b) :
    (above b A).card = (Fintype.card α-A.card).choose (b-A.card) := by
  rw [← card_univ,← card_sdiff_of_subset (subset_univ A),← card_powersetCard]
  apply card_bij' (fun B _ => B \ A) (fun C _ => A ∪ C)
  · intro B hb
    obtain ⟨hc,hs⟩ := above_mem.mp hb
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),
      by rw [card_sdiff_of_subset hs,hc]⟩
  · intro C hc
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hc
    exact above_mem.mpr ⟨by rw [card_union_of_disjoint (disjoint_of_subset_right hs disjoint_sdiff),
      he,Nat.add_sub_of_le h],subset_union_left⟩
  · exact fun _ hb => union_sdiff_of_subset (above_mem.mp hb).2
  exact fun _ hc => union_sdiff_cancel_left
    (disjoint_of_subset_right (mem_powersetCard.mp hc).1 disjoint_sdiff)

def bilinear (a b : ℕ) (f g : Finset α → ℝ) :=
  ∑ B ∈ layer α b, ∑ A ∈ powersetCard a B, f A*g B

lemma reverse (a b : ℕ) (f g : Finset α → ℝ) :
    bilinear a b f g = ∑ A ∈ layer α a, ∑ B ∈ above b A, f A*g B := by
  have e (B : Finset α) : powersetCard a B = (layer α a).filter fun A => A ⊆ B := by
    ext A;simp [mem_powersetCard,and_comm]
  unfold bilinear above
  conv_rhs => rw [show (∑ A ∈ layer α a, ∑ B ∈ (layer α b).filter (fun B => A ⊆ B), f A*g B) =
      ∑ A ∈ layer α a, ∑ B ∈ layer α b, if A ⊆ B then f A*g B else 0 from
      sum_congr rfl (fun _ _ => sum_filter _ _),sum_comm]
  exact sum_congr rfl fun B _ => by rw [e,sum_filter]

omit [DecidableEq α] in
lemma up (a b : ℕ) (f g : Finset α → ℝ) :
    avg (layer α b) (fun B => avg (powersetCard a B) f * g B) =
    (((Fintype.card α).choose b:ℝ)*b.choose a)⁻¹ * bilinear a b f g := by
  rw [avg,layer_size,mul_inv,mul_assoc,bilinear]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun B hb => by rw [avg,card_powersetCard,layer_mem.mp hb,mul_assoc,sum_mul]

lemma down (h : a ≤ b) (f g : Finset α → ℝ) :
    avg (layer α a) (fun A => f A * avg (above b A) g) =
    (((Fintype.card α).choose b:ℝ)*b.choose a)⁻¹ * bilinear a b f g := by
  rw [avg,layer_size,← Nat.cast_mul,Nat.choose_mul h,Nat.cast_mul,mul_inv,mul_assoc,reverse]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro A ha
  rw [avg,above_size _ ((layer_mem.mp ha).le.trans h),layer_mem.mp ha,mul_left_comm,mul_sum]

end Cube
end Babai
end

noncomputable section -- Babai.SliceCost
/-! An exact joint mass identity for two slices of the cube. -/

open Real Finset
namespace Babai
namespace Cube
open Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {p q t x y : ℝ} {n k d a b : ℕ}

def jointAtom (n a b : ℕ) :=
  ((a:ℝ)/n)^a * ((b:ℝ)/n - (a:ℝ)/n)^(b-a) * (1-(b:ℝ)/n)^(n-b)

def pairMass (n a b : ℕ) := mass n ((b:ℝ)/n) b * mass b ((a:ℝ)/b) a

lemma pair_mass (ha : 0 < a) (hab : a < b) (hb : b < n) :
    1 ≤ ((n:ℝ)+1)^2 * pairMass n a b := by
  have hp := mode_bound ha hab
  have hq := mode_bound (ha.trans hab) hb
  have a := (mul_le_mul hq hp zero_le_one (zero_le_one.trans hq))
  rw [one_mul,mul_mul_mul_comm] at a
  have c := Nat.cast_le (α:=ℝ) |>.mpr hb.le
  exact a.trans (mul_le_mul_of_nonneg_right
    (by rw [sq];gcongr : ((n:ℝ)+1)*((b:ℝ)+1) ≤ ((n:ℝ)+1)^2)
    (nonneg_of_mul_nonneg_right (zero_le_one.trans a) (by positivity)))

lemma pair_eq (ha : 0 < a) (hab : a < b) (hb : b < n) :
    pairMass n a b = ((n.choose b:ℝ)*b.choose a) * jointAtom n a b := by
  have hp := ha.trans hab
  have hq := hp.trans hb
  have e : (a:ℝ)/n = (a/b)*((b:ℝ)/n) := by field_simp
  have v : (b:ℝ)/n - (a:ℝ)/n = (1-a/b)*((b:ℝ)/n) := by field_simp
  have w : ((b:ℝ)/n)^b = ((b:ℝ)/n)^a * ((b:ℝ)/n)^(b-a) := by
    rw [← pow_add,Nat.add_sub_of_le hab.le]
  rw [pairMass,mass,mass,jointAtom,v,e,w,mul_pow,mul_pow]
  ring

def onSize (a : ℕ) (f : Finset α → ℝ) (A : Finset α) := bit (A.card = a) * f A

omit [DecidableEq α] in
lemma sum_level (k : ℕ) (f : Finset α → ℝ) :
    (∑ A, bit (A.card = k)*f A) = ∑ A ∈ layer α k, f A := by
  have e : layer α k = univ.filter (fun A : Finset α => A.card = k) := by ext;simp
  rw [e,sum_filter]
  exact sum_congr rfl fun A _ => by simp [bit,ite_mul]

lemma cross_layer (a b : ℕ) (f g : Finset α → ℝ) :
    cross ((a:ℝ)/Fintype.card α) ((b:ℝ)/Fintype.card α) (onSize a f) (onSize b g) =
      jointAtom (Fintype.card α) a b * bilinear a b f g := by
  let J := joint (α:=α) ((a:ℝ)/Fintype.card α) ((b:ℝ)/Fintype.card α)
  have e (A : Finset α) :
      (∑ B, J A B * onSize a f A * onSize b g B) =
        bit (A.card = a) * ∑ B ∈ layer α b, J A B * f A * g B := by
    rw [← sum_level b (fun B => J A B * f A * g B),mul_sum]
    exact sum_congr rfl fun B _ => by unfold onSize;ring
  change (∑ A, ∑ B, J A B * onSize a f A * onSize b g B) = _
  simp_rw [e]
  rw [sum_level a (fun A => ∑ B ∈ layer α b, J A B * f A * g B),reverse,mul_sum]
  apply sum_congr rfl
  intro A ha
  rw [above,sum_filter,mul_sum]
  apply sum_congr rfl
  intro B hb
  by_cases h : A ⊆ B
  · rw [ite_eq_left h]
    unfold J jointAtom
    rw [joint_nested h,layer_mem.mp ha,layer_mem.mp hb]; ring
  rw [ite_eq_right h,mul_zero]
  unfold J;rw [joint_zero h,zero_mul,zero_mul]

end Cube
end Babai
end

noncomputable section -- Babai.SliceNoise
/-! Fixed-size bilinear estimate in a form symmetric in which side has
small low-degree coefficients. -/

open Real Finset
namespace Babai
namespace Cube
open Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {p q t x y : ℝ} {n k d a b : ℕ}

variable {f g : Finset α → ℝ}

def meanJoint (a b : ℕ) (f g : Finset α → ℝ) :=
  (((Fintype.card α).choose b:ℝ)*b.choose a)⁻¹ * bilinear a b f g

lemma uncondition (ha : 0 < a) (hab : a < b) (hb : b < Fintype.card α)
    (f g : Finset α → ℝ) :
    pairMass (Fintype.card α) a b * meanJoint a b f g =
    cross ((a:ℝ)/Fintype.card α) ((b:ℝ)/Fintype.card α) (onSize a f) (onSize b g) := by
  have v := (Nat.choose_pos hb.le).ne'
  have w := (Nat.choose_pos hab.le).ne'
  rw [cross_layer,pair_eq ha hab hb,meanJoint]
  field_simp

lemma corr_estimate (ha : 0 < a) (hab : a < b) (hb : b < n) :
    corr ((a:ℝ)/n) ((b:ℝ)/n) ≤ √((a:ℝ)/b) ∧ √((a:ℝ)/b) ≤ 1 := by
  have bp := ha.trans hab
  have np := bp.trans hb
  have h := probability ha (hab.trans hb)
  have j := probability bp hb
  have ab := Nat.cast_le (α:=ℝ) |>.mpr hab.le
  constructor
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [h.csq j,sq_sqrt (by positivity),div_div_div_cancel_right₀ (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one h.neg).mpr
      (sub_le_sub_left (div_le_div_of_nonneg_right ab (by positivity)) _))
  exact sqrt_le_iff.mpr ⟨zero_le_one,by rw [one_pow];exact (div_le_one (by positivity)).mpr ab⟩

omit [DecidableEq α] [Fintype α] in
lemma keep_bound (a : ℕ) (hf : ∀ A, |f A| ≤ x) (A : Finset α) : |onSize a f A| ≤ x :=
  (abs_mul _ _).le.trans ((mul_le_of_le_one_left (abs_nonneg _)
    (by rw [abs_of_nonneg (bit_pos _)];exact bit_le _)).trans (hf A))

def penalty (n a b d : ℕ) (t x : ℝ) :=
  ((n:ℝ)+1)^2 * (t * (((n:ℝ)+1)*(n:ℝ)^d) + (√((a:ℝ)/b))^d * x)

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
  have pm := pair_mass ha hab hb
  have pp := nonneg_of_mul_nonneg_right (zero_le_one.trans pm) (by positivity)
  rw [← uncondition ha hab hb,abs_mul,abs_of_nonneg pp] at e
  apply (le_mul_of_one_le_left (abs_nonneg _) pm).trans
  rw [mul_assoc,penalty]
  refine mul_le_mul_of_nonneg_left (e.trans (add_le_add_right ?_ _)) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.cpos j).le c _)
    (mul_nonneg ((abs_nonneg _).trans (hf ∅)) ((abs_nonneg _).trans (hg ∅)))

end Cube
end Babai
end

noncomputable section -- Babai.SliceAverage
/-! The two conditional averages are controlled in L¹. -/

open Real Finset
namespace Babai
namespace Cube
open Classical
variable {α : Type*} [Fintype α] [DecidableEq α] {p q t x y : ℝ} {n k d a b : ℕ}

variable {f : Finset α → ℝ}

def tiny (a d : ℕ) (t : ℝ) (f : Finset α → ℝ) :=
  ∀ I : Finset α, I.card < d → |coeff ((a:ℝ)/Fintype.card α) (onSize a f) I| ≤ t

def direction (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1

lemma satisfy (x : ℝ) : x*direction x = |x| := by
  by_cases h : 0 ≤ x
  · rw [direction,ite_eq_left h,mul_one,abs_of_nonneg h]
  rw [direction,ite_eq_right h,mul_neg_one,abs_of_neg (lt_of_not_ge h)]

lemma dir_le (x : ℝ) : |direction x| ≤ 1 := by unfold direction;split <;> simp

theorem up_average (ha : 0 < a) (hab : a < b) (hb : b < Fintype.card α)
    (hf : ∀ A, |f A| ≤ x) (ht : 0 ≤ t) (low : tiny a d t f) :
    avg (layer α b) (fun B => |avg (powersetCard a B) f|) ≤
      penalty (Fintype.card α) a b d t x := by
  let g (B : Finset α) := direction (avg (powersetCard a B) f)
  have hg (B : Finset α) : |g B| ≤ 1 := dir_le _
  have e : avg (layer α b) (fun B => |avg (powersetCard a B) f|) = meanJoint a b f g := by
    simpa only [meanJoint,g,satisfy] using up a b f g
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [← mul_one x]
  apply slice_noise ha hab hb hf hg ht
  intro I hi
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (coeff_le (probability (ha.trans hab) hb) (keep_bound b hg) I)).trans (low I hi)

theorem down_average (ha : 0 < a) (hab : a < b) (hb : b < Fintype.card α)
    (hf : ∀ A, |f A| ≤ x) (ht : 0 ≤ t) (low : tiny b d t f) :
    avg (layer α a) (fun A => |avg (above b A) f|) ≤
      penalty (Fintype.card α) a b d t x := by
  let g (A : Finset α) := direction (avg (above b A) f)
  have hg (A : Finset α) : |g A| ≤ 1 := dir_le _
  have y (z : ℝ) : direction z * z = |z| := (mul_comm _ _).trans (satisfy _)
  have e : avg (layer α a) (fun A => |avg (above b A) f|) = meanJoint a b g f := by
    simpa only [meanJoint,g,y] using down hab.le g f
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [← one_mul x]
  apply slice_noise ha hab hb hg hf ht
  intro I hi
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (coeff_le (probability ha (hab.trans hb)) (keep_bound a hg) I)).trans (low I hi)

end Cube
end Babai
end

noncomputable section -- Babai.PermuteSets
/-! Permuting the labels commutes with the biased Fourier expansion. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n k d a b : ℕ} {B : Finset (A n)} {μ : Law B}
  {U V : Finset (Fin n)} {ε L t x : ℝ}

namespace Nest
open Cube
variable {F : Finset (Fin n) → Sym n → ℝ}

def rename (v : Sym n) (D : Finset (Fin n)) := D.map v.toEmbedding

@[simp] lemma renamed_card (v : Sym n) (D : Finset (Fin n)) :
    (rename v D).card = D.card := card_map _

@[simp] lemma renamed_mem (v : Sym n) (D : Finset (Fin n)) (i : Fin n) :
    v i ∈ rename v D ↔ i ∈ D := by
  rw [rename,mem_map_equiv,Equiv.symm_apply_apply]

def onSets (v : Sym n) : Equiv.Perm (Finset (Fin n)) where
  toFun := rename v
  invFun := rename v.symm
  left_inv D := by ext i;rw [rename,mem_map_equiv,Equiv.symm_symm,renamed_mem]
  right_inv D := by ext i;rw [rename,mem_map_equiv,renamed_mem]

lemma equivariant (p : ℝ) (I D : Finset (Fin n)) (v : Sym n) :
    Cube.char p (rename v I) (rename v D) = Cube.char p I D := by
  unfold Cube.char
  rw [rename,prod_map]
  refine prod_congr rfl fun i _ => ?_
  change (bit (v i ∈ rename v D)-p)/sd p = _
  rw [renamed_mem]
  rfl

lemma renamed_query (p : ℝ) (I D : Finset (Fin n)) :
    Queries I (fun v => Cube.char p (rename v I) D) := by
  intro v w hw
  dsimp only [Cube.char,rename]
  rw [prod_map,prod_map]
  exact prod_congr rfl fun i hi => congrArg (Cube.sign p D) (hw i hi)

lemma pull (p : ℝ) (a : ℕ) (F : Finset (Fin n) → Sym n → ℝ)
    (I : Finset (Fin n)) (v : Sym n) :
    coeff p (onSize a (fun D => F (rename v D) v)) I =
      coeff p (onSize a (fun D => F D v)) (rename v I) := by
  unfold coeff
  refine Fintype.sum_equiv (onSets v) _ _ fun D => ?_
  change _ = weight p (rename v D) * (Cube.char _ _ (rename v D) *
    onSize a (fun D => F D v) (rename v D))
  rw [equivariant,weight_eq,weight_eq,onSize,onSize,renamed_card]

lemma depends (p : ℝ) (a : ℕ) (hf : ∀ D, Queries U (F D)) (I : Finset (Fin n)) :
    Queries (I ∪ U) (fun v => coeff p (onSize a (fun D => F (rename v D) v)) I) := by
  intro v w h
  dsimp only
  rw [pull,pull,coeff,coeff]
  exact sum_congr rfl fun D _ => by
    have a : Cube.char p (rename v I) D = Cube.char p (rename w I) D :=
      renamed_query p I D v w (fun i hi => h i (mem_union_left _ hi))
    simp only [onSize,hf D v w (fun i hi => h i (mem_union_right _ hi)),a]

end Nest
end Babai.Alt
end

noncomputable section -- Babai.LowQueries
/-! Each coefficient of the *averaged* discrepancy is a single bounded
test on the prescribed labels together with the character coordinates. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n k d a b : ℕ} {B : Finset (A n)} {μ : Law B}
  {U V : Finset (Fin n)} {ε L t x : ℝ}

namespace Nest
open Cube
variable {F : Finset (Fin n) → Sym n → ℝ}

def discrepancy (μ : Law B) (F : Finset (Fin n) → Sym n → ℝ) (D : Finset (Fin n)) :=
  μ.mean (fun v => F (rename v.val D) v.val) -
    (randomPerm n).mean (fun v => F (rename v D) v)

lemma magnitude (μ : Law B) (size : ∀ D v, |F D v| ≤ L) (D : Finset (Fin n)) :
    |discrepancy μ F D| ≤ 2*L := by
  have u := μ.cap (fun v => F (rename v.val D) v.val) L
    (fun _ _ => (abs_le.mp (size _ _)).2)
  have v := μ.lower (fun v => F (rename v.val D) v.val) (-L)
    (fun _ _ => (abs_le.mp (size _ _)).1)
  have w := (randomPerm n).cap (fun v => F (rename v D) v) L
    (fun _ _ => (abs_le.mp (size _ _)).2)
  have z := (randomPerm n).lower (fun v => F (rename v D) v) (-L)
    (fun _ _ => (abs_le.mp (size _ _)).1)
  unfold discrepancy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma exchange {T : Type*} {W : Finset T} (ν : Law W)
    (p : ℝ) (a : ℕ) (f : T → Finset (Fin n) → ℝ) (I : Finset (Fin n)) :
    coeff p (onSize a (fun D => ν.mean fun v => f v D)) I =
      ν.mean (fun v => coeff p (onSize a (f v)) I) := by
  unfold coeff onSize
  rw [ν.linear_sum univ (fun D v => weight p D * (Cube.char p I D * (bit (D.card = a) * f v D)))]
  exact sum_congr rfl fun D _ => by rw [ν.scale,ν.scale,ν.scale]

lemma low_queries (h : μ.Mixes (Tuples n k) ε) (hk : k+2 ≤ n)
    (ha : 0 < a) (han : a < n) (he : 0 ≤ ε) (hu : d ≤ k+1-U.card)
    (hd : 1 ≤ d) (hf : ∀ D, Queries U (F D)) (size : ∀ D v, |F D v| ≤ L) :
    tiny a d (ε*(2*L)) (discrepancy μ F) := by
  intro I hi
  let p := (a:ℝ)/Fintype.card (Fin n)
  let f (v : Sym n) (D : Finset (Fin n)) := F (rename v D) v
  let φ (v : Sym n) := coeff p (onSize a (f v)) I
  have c : (I ∪ U).card ≤ k := (card_union_le _ _).trans (by omega)
  have b : Bias p := by unfold p;rw [Fintype.card_fin];exact probability ha han
  have t := query_error (f:=φ) h hk c (depends p a hf I) he
    (fun v => coeff_le b (keep_bound a (fun D => size (rename v D) v)) I)
  have e : coeff p (onSize a (discrepancy μ F)) I =
      μ.mean (fun v => φ v.val) - (randomPerm n).mean φ := by
    unfold φ
    rw [← exchange μ p a (fun v => f v.val),← exchange (randomPerm n)]
    unfold coeff discrepancy onSize f
    simp only [mul_sub,sum_sub_distrib]
  rw [e]
  exact t

end Nest
end Babai.Alt
end

noncomputable section -- Babai.Nested
/-! A self-contained nested-set comparison via independent Bernoulli
coordinates followed by conditioning on both cardinalities. -/

open Real Finset
namespace Babai.Alt
open Classical
variable {n k d a b : ℕ} {B : Finset (A n)} {μ : Law B}
  {U V : Finset (Fin n)} {ε L t x : ℝ}

namespace Nest
open Cube
variable {F : Finset (Fin n) → Sym n → ℝ}

def rate (n k a b d : ℕ) :=
  (n:ℝ)^5 * ((n:ℝ)^d * precision n k + (√((a:ℝ)/b))^d)

lemma cost (hn : 16 ≤ n) (hl : 0 ≤ L) (hl' : L ≤ n) :
    penalty n a b d (precision n k*(2*L)) (2*L) ≤ rate n k a b d := by
  have h : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have ha : (n:ℝ)+1 ≤ 2*n := by linarith
  have a₁ : ((n:ℝ)+1)^3 * (2*L) ≤ (n:ℝ)^5 := calc
    _ ≤ (2*(n:ℝ))^3 * (2*n) := by gcongr
    _ = 16*(n:ℝ)^4 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (n:ℝ)^4)).trans_eq (by ring)
  have a₂ : ((n:ℝ)+1)^2 * (2*L) ≤ (n:ℝ)^5 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3))
      (by positivity : 0 ≤ 2*L)).trans a₁
  have p : 0 ≤ precision n k := by unfold precision;positivity
  unfold penalty rate
  linarith only [mul_le_mul_of_nonneg_right a₁
    (by positivity : 0 ≤ (n:ℝ)^d*precision n k),mul_le_mul_of_nonneg_right a₂
    (by positivity : 0 ≤ (√((a:ℝ)/b))^d)]

structure Range (n k a b d : ℕ) : Prop where
  large : 16 ≤ n
  hk : k+2 ≤ n
  pos : 0 < a
  ab : a < b
  bn : b < n
  degree : 1 ≤ d

theorem smaller (r : Range n k a b d)
    (h : μ.Mixes (Tuples n k) (precision n k)) (hu : d ≤ k+1-U.card)
    (hf : ∀ D, Queries U (F D)) (size : ∀ D v, |F D v| ≤ (n:ℝ)) :
    avg (layer (Fin n) b) (fun T => |avg (powersetCard a T) (discrepancy μ F)|) ≤
      rate n k a b d := by
  have he : 0 ≤ precision n k := by unfold precision;positivity
  have low := low_queries h r.hk r.pos (r.ab.trans r.bn) he hu r.degree hf size
  have q := up_average r.pos r.ab (by rw [Fintype.card_fin];exact r.bn)
    (magnitude μ size) (by positivity) low
  rw [Fintype.card_fin] at q
  exact q.trans (cost r.large (by positivity) le_rfl)

theorem larger (r : Range n k a b d)
    (h : μ.Mixes (Tuples n k) (precision n k)) (hu : d ≤ k+1-U.card)
    (hf : ∀ D, Queries U (F D)) (size : ∀ D v, |F D v| ≤ (n:ℝ)) :
    avg (layer (Fin n) a) (fun T => |avg (above b T) (discrepancy μ F)|) ≤
      rate n k a b d := by
  have he : 0 ≤ precision n k := by unfold precision;positivity
  have low := low_queries h r.hk (r.pos.trans r.ab) r.bn he hu r.degree hf size
  have q := down_average r.pos r.ab (by rw [Fintype.card_fin];exact r.bn)
    (magnitude μ size) (by positivity) low
  rw [Fintype.card_fin] at q
  exact q.trans (cost r.large (by positivity) le_rfl)

end Nest
end Babai.Alt
end
