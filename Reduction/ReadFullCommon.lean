import Reduction.Probability

/-! Lemma 6.1. The permutations may have different pair laws, and the
sets may be different. The sample space is the joint experiment. -/

open Finset
open scoped Classical
noncomputable section
namespace Babai.Alt.Reading.FullCommon

variable {Ω X : Type*} [Fintype Ω] {B : Finset X} {ν : Law B}
    {t n : ℕ} {V : Fin t → X → Equiv.Perm Ω} {ε : ℝ}

/-- Independence of the random permutations under the joint law ν. -/
def Independent (ν : Law B) (V : Fin t → X → Equiv.Perm Ω) : Prop :=
  ∀ E : Fin t → Equiv.Perm Ω → Prop,
    ν.prob (fun w => ∀ i, E i (V i w)) =
      ∏ i, ν.prob (fun w => E i (V i w))

def PairLaw (ν : Law B) (v : X → Equiv.Perm Ω) (ε : ℝ) : Prop :=
  ∀ a b x y, a ≠ b → x ≠ y →
    |(Fintype.card Ω : ℝ) * ((Fintype.card Ω : ℝ)-1) *
      ν.prob (fun w => v w a = x ∧ v w b = y) - 1| ≤ ε

def expected (A₀ : Finset Ω) (A : Fin t → Finset Ω) : ℝ :=
  (A₀.card:ℝ) * ∏ i, ((A i).card:ℝ) / Fintype.card Ω

def commonCount (V : Fin t → X → Equiv.Perm Ω) (A₀ : Finset Ω)
    (A : Fin t → Finset Ω) (w : X) : ℝ :=
  ((A₀.filter fun x => ∀ i, (V i w).symm x ∈ A i).card:ℝ)

omit [Fintype Ω] in
lemma commonCount_eq (V : Fin t → X → Equiv.Perm Ω) (A₀ : Finset Ω)
    (A : Fin t → Finset Ω) (w : X) :
    commonCount V A₀ A w =
      ((A₀.filter fun x => ∀ i, x ∈ (A i).image (V i w)).card:ℝ) := by
  unfold commonCount
  congr 2
  apply filter_congr
  intro x _
  refine forall_congr' fun i => ⟨fun h => ?_,fun h => ?_⟩
  · exact mem_image.mpr ⟨_,h,Equiv.apply_symm_apply _ _⟩
  obtain ⟨z,hz,e⟩ := mem_image.mp h
  rw [← e,Equiv.symm_apply_apply]
  exact hz

section Single
variable {v : X → Equiv.Perm Ω}

lemma pair_bounds (hm : 2 ≤ Fintype.card Ω) (h : PairLaw ν v ε)
    {a b x y : Ω} (hab : a ≠ b) (hxy : x ≠ y) :
    let m := (Fintype.card Ω : ℝ)
    let p := ν.prob (fun w => v w a = x ∧ v w b = y)
    (1-ε)/(m*(m-1)) ≤ p ∧ p ≤ (1+ε)/(m*(m-1)) := by
  intro m p
  have h₂ : 2 ≤ m := by unfold m; exact_mod_cast hm
  have hpos : 0 < m*(m-1) := mul_pos (by linarith) (by linarith)
  obtain ⟨l,u⟩ := abs_le.mp (h a b x y hab hxy)
  change -ε ≤ m*(m-1)*p-1 at l
  change m*(m-1)*p-1 ≤ ε at u
  rw [div_le_iff₀ hpos,le_div_iff₀ hpos]
  constructor <;> linarith only [l,u]

lemma point_bounds (hm : 2 ≤ Fintype.card Ω) (h : PairLaw ν v ε) (a x : Ω) :
    let m := (Fintype.card Ω : ℝ)
    (1-ε)/m ≤ ν.prob (fun w => v w a = x) ∧
      ν.prob (fun w => v w a = x) ≤ (1+ε)/m := by
  intro m
  obtain ⟨b,hb⟩ := Fintype.exists_ne_of_one_lt_card hm a
  let D := (univ : Finset Ω).erase x
  have split : ν.prob (fun w => v w a = x) =
      ∑ y ∈ D, ν.prob (fun w => v w a = x ∧ v w b = y) := by
    unfold Law.prob
    rw [← ν.linear_sum D (fun y w => bit (v w a = x ∧ v w b = y))]
    apply ν.congr
    intro w _
    by_cases ha : v w a = x
    · have mem : v w b ∈ D :=
        mem_erase.mpr ⟨fun e => hb ((v w).injective (e.trans ha.symm)),mem_univ _⟩
      rw [sum_eq_single_of_mem (v w b) mem (fun _ _ ne => bit_no (fun z => ne z.2.symm))]
      simp [ha]
    simp [ha]
  have card : (D.card:ℝ) = m-1 := by
    rw [show D = univ.erase x from rfl, card_erase_of_mem (mem_univ x),card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card Ω),Nat.cast_one]
  have h₂ : 2 ≤ m := by unfold m; exact_mod_cast hm
  have cancel (c : ℝ) : (∑ _y ∈ D, c/(m*(m-1))) = c/m := by
    rw [sum_const,nsmul_eq_mul,card]
    have hm' : 0 < m := by linarith
    have hm'' : 0 < m-1 := by linarith
    field_simp
  rw [split,← cancel (1-ε),← cancel (1+ε)]
  exact ⟨sum_le_sum fun _ hy => (pair_bounds hm h hb.symm (mem_erase.mp hy).1.symm).1,
    sum_le_sum fun _ hy => (pair_bounds hm h hb.symm (mem_erase.mp hy).1.symm).2⟩

lemma hit_bounds (hm : 2 ≤ Fintype.card Ω) (h : PairLaw ν v ε) (A : Finset Ω) (x : Ω) :
    let β := (A.card:ℝ)/Fintype.card Ω
    let p := ν.prob (fun w => (v w).symm x ∈ A)
    (1-ε)*β ≤ p ∧ p ≤ (1+ε)*β := by
  intro β p
  have split : p = ∑ a ∈ A, ν.prob (fun w => v w a = x) := by
    unfold p Law.prob
    rw [← ν.linear_sum A (fun a w => bit (v w a = x))]
    apply ν.congr
    intro w _
    by_cases hx : (v w).symm x ∈ A
    · rw [sum_eq_single_of_mem ((v w).symm x) hx (fun a _ ha =>
        bit_no (fun e => ha ((v w).symm_apply_eq.mpr e.symm).symm))]
      simp [hx]
    rw [bit_no hx, sum_eq_zero]
    intro a ha
    exact bit_no fun e => hx (((v w).symm_apply_eq.mpr e.symm).symm ▸ ha)
  have weight (c : ℝ) : (∑ _a ∈ A, c/(Fintype.card Ω:ℝ)) = c*β := by
    rw [sum_const,nsmul_eq_mul]
    unfold β
    ring
  rw [split,← weight (1-ε),← weight (1+ε)]
  exact ⟨sum_le_sum fun a _ => (point_bounds hm h a x).1,
    sum_le_sum fun a _ => (point_bounds hm h a x).2⟩

/-- Count ordered distinct preimages, so the denominator m(m-1) costs no
extra factor, even when A is almost all of Ω. -/
lemma two_hits (hm : 2 ≤ Fintype.card Ω) (h : PairLaw ν v ε) (he : 0 ≤ ε)
    (A : Finset Ω) {x y : Ω} (ne : x ≠ y) :
    ν.prob (fun w => (v w).symm x ∈ A ∧ (v w).symm y ∈ A) ≤
      (1+ε)*((A.card:ℝ)/Fintype.card Ω)^2 := by
  let m := (Fintype.card Ω : ℝ)
  refine (ν.union_bound A.offDiag (fun u w => v w u.1 = x ∧ v w u.2 = y)
    (r:=(1+ε)/(m*(m-1))) ?_ ?_).trans ?_
  · intro w _ hw
    exact ⟨((v w).symm x,(v w).symm y),mem_offDiag.mpr
      ⟨hw.1,hw.2,fun e => ne ((v w).symm.injective e)⟩,
      Equiv.apply_symm_apply _ _,Equiv.apply_symm_apply _ _⟩
  · exact fun _ hu => (pair_bounds hm h (mem_offDiag.mp hu).2.2 ne).2
  have ma : (A.card:ℝ) ≤ m := Nat.cast_le.mpr (card_le_univ _)
  have h₂ : 2 ≤ m := by unfold m; exact_mod_cast hm
  have h₀ : 0 < m := by linarith
  have h₁ : 0 < m-1 := by linarith
  have ca : A.card ≤ A.card*A.card := by nlinarith
  rw [offDiag_card,Nat.cast_sub ca,Nat.cast_mul]
  change _ ≤ (1+ε)*((A.card:ℝ)/m)^2
  field_simp
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.card) (sub_nonneg.mpr ma)]

end Single

private lemma pow_upper (e : ℝ) (he : 0 ≤ e) (ht : (t:ℝ)*e ≤ 1/2) :
    (1+e)^t ≤ 1+2*(t:ℝ)*e := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ] at ht ⊢
    have prev : (t:ℝ)*e ≤ 1/2 := by linarith only [ht,he]
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih prev) (by positivity : 0 ≤ 1+e)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right prev he]

private lemma product_loss (hn : 2 ≤ n) (ht : t ≤ n) :
    let e := ((n:ℝ)^20)⁻¹
    let δ : ℝ := 2/(n:ℝ)^19
    e ≤ 1 ∧ δ*(n:ℝ) ≤ 1/4 ∧ 1-δ ≤ (1-e)^t ∧ (1+e)^t ≤ 1+δ := by
  intro e δ
  have n₂ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  have ep : 0 ≤ e := by unfold e; positivity
  have dp : 0 ≤ δ := by unfold δ; positivity
  have el : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have small : δ*(n:ℝ) ≤ 1/4 := by
    have h : (8:ℝ) ≤ (n:ℝ)^18 :=
      (by norm_num : (8:ℝ) ≤ (2:ℝ)^18).trans (pow_le_pow_left₀ (by norm_num) n₂ _)
    unfold δ
    field_simp
    linarith only [h]
  have dl : δ ≤ 1/4 :=
    (le_mul_of_one_le_right dp (by linarith : 1 ≤ (n:ℝ))).trans small
  have tl : (t:ℝ)*e ≤ δ/2 := by
    unfold e δ
    field_simp
    exact_mod_cast ht
  have low := one_add_mul_le_pow (show -2 ≤ -e by linarith only [el]) t
  rw [sub_eq_add_neg 1 e]
  exact ⟨el,small,by linarith only [tl,dp,low],
    (pow_upper e ep (by linarith only [tl,dl])).trans (by linarith only [tl])⟩

/-- The first moment and second factorial moment, with relative error
at most 2/n^19 uniformly throughout t ≤ n. -/
theorem moments (hm : 2 ≤ Fintype.card Ω) (hn : Fintype.card Ω ≤ n) (ht : t ≤ n)
    (ind : Independent ν V) (laws : ∀ i, PairLaw ν (V i) ((n:ℝ)^20)⁻¹)
    (A₀ : Finset Ω) (A : Fin t → Finset Ω) :
    let μ := expected A₀ A
    let N := commonCount V A₀ A
    let δ : ℝ := 2/(n:ℝ)^19
    (1-δ)*μ ≤ ν.mean N ∧ ν.mean N ≤ (1+δ)*μ ∧
      ν.mean (fun w => N w * (N w - 1)) ≤ (1+δ)*μ^2 := by
  intro μ N δ
  let e := ((n:ℝ)^20)⁻¹
  let β (i : Fin t) := ((A i).card:ℝ)/Fintype.card Ω
  let p := ∏ i, β i
  let P (x : Ω) (w : X) := ∀ i, (V i w).symm x ∈ A i
  have ep : 0 ≤ e := by unfold e; positivity
  have dp : 0 ≤ δ := by unfold δ; positivity
  have bp (i) : 0 ≤ β i := by unfold β; positivity
  have pp : 0 ≤ p := prod_nonneg fun i _ => bp i
  obtain ⟨el,_,low,high⟩ := product_loss (hm.trans hn) ht
  have single (x : Ω) : (1-δ)*p ≤ ν.prob (P x) ∧ ν.prob (P x) ≤ (1+δ)*p := by
    rw [show ν.prob (P x) = _ from ind (fun i v => v.symm x ∈ A i)]
    have l : (∏ i, (1-e)*β i) ≤ ∏ i, ν.prob (fun w => (V i w).symm x ∈ A i) :=
      prod_le_prod (fun i _ => mul_nonneg (sub_nonneg.mpr el) (bp i))
        (fun i _ => (hit_bounds hm (laws i) (A i) x).1)
    have u : (∏ i, ν.prob (fun w => (V i w).symm x ∈ A i)) ≤ ∏ i, (1+e)*β i :=
      prod_le_prod (fun _ _ => ν.prob_nonneg _) (fun i _ => (hit_bounds hm (laws i) (A i) x).2)
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at l u
    exact ⟨(mul_le_mul_of_nonneg_right low pp).trans l,
      u.trans (mul_le_mul_of_nonneg_right high pp)⟩
  have pair (x y : Ω) (ne : x ≠ y) :
      ν.prob (fun w => P x w ∧ P y w) ≤ (1+δ)*p^2 := by
    let E (i : Fin t) (v : Equiv.Perm Ω) := v.symm x ∈ A i ∧ v.symm y ∈ A i
    refine (ν.prob_mono (Q:=fun w => ∀ i, E i (V i w))
      (fun _ _ h i => ⟨h.1 i,h.2 i⟩)).trans ?_
    rw [ind E]
    have u : (∏ i, ν.prob (fun w => E i (V i w))) ≤ ∏ i, (1+e)*(β i)^2 :=
      prod_le_prod (fun _ _ => ν.prob_nonneg _)
        (fun i _ => two_hits hm (laws i) ep (A i) ne)
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow] at u
    exact u.trans (mul_le_mul_of_nonneg_right high (sq_nonneg p))
  have mean : ν.mean N = ∑ x ∈ A₀, ν.prob (P x) := ν.mean_count A₀ P
  change (1-δ)*((A₀.card:ℝ)*p) ≤ _ ∧ _ ≤ (1+δ)*((A₀.card:ℝ)*p) ∧
    _ ≤ (1+δ)*((A₀.card:ℝ)*p)^2
  refine ⟨?_,?_,?_⟩
  · rw [mean,mul_left_comm,← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun x _ => (single x).1)
  · rw [mean,mul_left_comm,← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ (fun x _ => (single x).2)
  have sqb := ν.second_count A₀ P (show 0 ≤ (1+δ)*p^2 by positivity)
    (fun x _ y _ ne => pair x y ne)
  change ν.mean (fun w => N w ^ 2) ≤ ν.mean N + (A₀.card:ℝ)^2*((1+δ)*p^2) at sqb
  rw [show (fun w => N w * (N w - 1)) = (fun w => N w ^ 2 - N w) from
    funext (fun w => by ring),ν.mean_sub]
  linarith only [sqb]

/-- Lemma 6.1: except with probability 8/μ, the common count lies in
[μ/2,2μ]. The sample space allows arbitrary finite, nonidentical laws. -/
theorem common_intersection (hm : 2 ≤ Fintype.card Ω) (hn : Fintype.card Ω ≤ n)
    (ht : t ≤ n) (ind : Independent ν V)
    (laws : ∀ i, PairLaw ν (V i) ((n:ℝ)^20)⁻¹)
    {A₀ : Finset Ω} {A : Fin t → Finset Ω} (ha : A₀.Nonempty) (hb : ∀ i, (A i).Nonempty) :
    let μ := expected A₀ A
    let N := commonCount V A₀ A
    ν.prob (fun w => N w < μ/2 ∨ 2*μ < N w) ≤ 8/μ := by
  intro μ N
  let δ : ℝ := 2/(n:ℝ)^19
  have mpos : 0 < (Fintype.card Ω:ℝ) := Nat.cast_pos.mpr (by omega)
  have mp : 0 < μ := mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ha))
    (prod_pos fun i _ => div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (hb i))) mpos)
  have cap : μ ≤ (n:ℝ) := by
    have hp : (∏ i, ((A i).card:ℝ)/Fintype.card Ω) ≤ 1 :=
      prod_le_one (fun _ _ => by positivity) (fun i _ =>
        (div_le_one mpos).mpr (Nat.cast_le.mpr (card_le_univ _)))
    exact (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) A₀.card) hp).trans
      (Nat.cast_le.mpr ((card_le_univ _).trans hn))
  have dp : 0 ≤ δ := by unfold δ; positivity
  have small : δ*(n:ℝ) ≤ 1/4 := (product_loss (hm.trans hn) ht).2.1
  have dc : δ*μ ≤ 1/4 := (mul_le_mul_of_nonneg_left cap dp).trans small
  have dl : δ ≤ 1/4 := (le_mul_of_one_le_right dp
    (show 1 ≤ (n:ℝ) by exact_mod_cast (by omega : 1 ≤ n))).trans small
  obtain ⟨lo,hi,pair⟩ := moments hm hn ht ind laws A₀ A
  change (1-δ)*μ ≤ ν.mean N at lo
  change ν.mean N ≤ (1+δ)*μ at hi
  change ν.mean (fun w => N w * (N w - 1)) ≤ (1+δ)*μ^2 at pair
  rw [show (fun w => N w * (N w - 1)) = (fun w => N w ^ 2 - N w) from
    funext (fun w => by ring),ν.mean_sub] at pair
  have mse : ν.mean (fun w => (N w - μ)^2) ≤ 2*μ := by
    rw [ν.deviation]
    linarith only [hi,pair,mul_le_mul_of_nonneg_left lo mp.le,
      mul_le_mul_of_nonneg_right dc mp.le,mul_le_mul_of_nonneg_right dl mp.le]
  have tail : (μ/2)^2 * ν.prob (fun w => N w < μ/2 ∨ 2*μ < N w) ≤
      ν.mean (fun w => (N w - μ)^2) := by
    apply ν.markov (fun _ _ => sq_nonneg _)
    intro w _ h
    rw [← sq_abs (N w - μ)]
    apply pow_le_pow_left₀ (by positivity)
    rcases h with h|h
    · linarith only [h,neg_le_abs (N w-μ)]
    linarith only [h,le_abs_self (N w-μ),mp]
  rw [le_div_iff₀ mp]
  apply le_of_mul_le_mul_left _ mp
  linarith only [tail,mse]

end Babai.Alt.Reading.FullCommon
end
