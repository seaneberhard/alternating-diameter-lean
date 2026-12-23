import Quantitative.Narrow
import Improved.Scale
import Mathlib.NumberTheory.Primorial

/-!
# A more economical cover of the possible cycle lengths

For a dyadic interval (P,2P] with H dividing P, the product of its primes
is strictly less than 2^(2P).  Closing a batch when its product reaches
2^(2H) therefore gives at most P/H batches, including the last one.
We keep the existing data type and improve the bound on its dyadic parts.
-/
noncomputable section
open Real Finset Babai.Lengths
namespace Diameter250.Cover
variable {n t H P S p a : ℕ}

lemma interval_strict (hp : 0 < P) (T : Finset ℕ)
    (h : ∀ q ∈ T, q.Prime ∧ P < q ∧ q ≤ P+P) : ∏ q ∈ T, q < 2^(2*P) := by
  have hd : (∏ q ∈ T, q) ∣ (P+P).choose P := by
    refine Finset.prod_primes_dvd _ (fun q hq => (h q hq).1.prime) ?_
    intro q hq
    obtain ⟨pr,lo,hi⟩ := h q hq
    apply (pr.dvd_iff_one_le_factorization (Nat.choose_ne_zero (by omega))).mpr
    exact central_carry pr (i:=1) one_pos (by simpa using lo) (by simpa using hi)
  rw [two_mul]
  exact (Nat.le_of_dvd (Nat.choose_pos (by omega)) hd).trans_lt
    (Nat.choose_lt_two_pow _ _ (by omega))

lemma dyadic_dvd (hH : Babai.Lengths.Scale H) (hP : Babai.Lengths.Scale P) (le : H ≤ P) : H ∣ P := by
  obtain ⟨i,rfl⟩ := hH
  obtain ⟨j,rfl⟩ := hP
  exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp le)

lemma split_interval (hH : Babai.Lengths.Scale H) (hP : Babai.Lengths.Scale P) (hle : H ≤ P) :
    ∃ D : Finset ℕ, H*D.card ≤ P ∧
      ∀ q, q.Prime → P < q → q ≤ 2*P →
        ∃ b ∈ D, 0 < b ∧ q ∣ b ∧ b ≤ 2^(2*H)*q := by
  let T := (Ioc P (2*P)).filter Nat.Prime
  have ht : ∀ q ∈ T, 0 < q := fun _ hq => (mem_filter.mp hq).2.pos
  have hb : ∏ q ∈ T, q < 2^(2*P) := by
    apply interval_strict hP.pos
    intro q hq
    obtain ⟨hi,pr⟩ := mem_filter.mp hq
    rw [two_mul] at hi
    exact ⟨pr,mem_Ioc.mp hi⟩
  have pos := hH.pos
  obtain ⟨D,hd,hcov⟩ := batches T ht
    (one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : 2*H ≠ 0))
  refine ⟨D,?_,fun q pr lo hi => hcov q (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,pr⟩)⟩
  have hh := hd.trans_lt (Nat.mul_lt_mul_of_pos_left hb (by positivity))
  rw [← pow_mul,← pow_add,Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)] at hh
  obtain ⟨k,hk⟩ := dyadic_dvd hH hP hle
  have z : D.card < k+1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ H)
    rw [Nat.mul_add,Nat.mul_one,← hk]
    rw [mul_assoc] at hh
    omega
  rw [hk]
  exact Nat.mul_le_mul_left _ (by omega)

def Efficient (d : Data H) : Prop :=
  ∀ P, H ≤ P → Babai.Lengths.Scale P → H*(d.D P).card ≤ P

theorem efficient_data (hH : Babai.Lengths.Scale H) : ∃ d : Data H, Efficient d := by
  obtain ⟨L,hL,small,pr⟩ := cover_exists hH
  have hd (P : ℕ) : ∃ D : Finset ℕ, H ≤ P →
      H*D.card ≤ 2*P ∧ (Babai.Lengths.Scale P → H*D.card ≤ P) ∧
      ∀ q, q.Prime → P < q → q ≤ 2*P → ∃ b ∈ D, 0 < b ∧ q ∣ b ∧ b ≤ 2^(2*H)*q := by
    by_cases le : H ≤ P
    · by_cases hp : Babai.Lengths.Scale P
      · obtain ⟨D,small,serve⟩ := split_interval hH hp le
        exact ⟨D,fun _ => ⟨by omega,fun _ => small,serve⟩⟩
      obtain ⟨D,hi,serve⟩ := prime_batches le hH.pos
      exact ⟨D,fun _ => ⟨hi,fun h => (hp h).elim,serve⟩⟩
    exact ⟨∅,fun h => (le h).elim⟩
  choose D hd using hd
  exact ⟨⟨hH,L,hL,small,pr,D,fun P h => (hd P h).1,fun P h => (hd P h).2.2⟩,
    fun P h => (hd P h).2.1⟩

lemma double_at {d : Data H} (g : Efficient d) (hs : S ∈ scales H t) :
    H*H*(d.doubleAt t S).card ≤ 2*t := by
  unfold Data.doubleAt
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [mul_sum]
  apply le_trans (b:=∑ z ∈ pairs t H S, S*z.1)
  · apply sum_le_sum
    rintro ⟨P,z⟩ h
    obtain ⟨hp,-⟩ := in_pairs.mp h
    apply le_trans (Nat.mul_le_mul_left _ card_image_le)
    rw [card_product]
    change H*H*((d.D P).card * (d.D S).card) ≤ S*P
    rw [mul_mul_mul_comm H H,Nat.mul_comm S]
    exact Nat.mul_le_mul (g P (in_scales.mp hp).1 (in_scales.mp hp).2.2)
      (g S (in_scales.mp hs).1 (in_scales.mp hs).2.2)
  rw [← mul_sum]
  exact pairs_sum t H (in_scales.mp hs).2.2.pos

lemma double_count {d : Data H} (g : Efficient d) (t : ℕ) :
    H*H*(d.double t).card ≤ (scales H t).card*(2*t) := by
  unfold Data.double
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [mul_sum]
  simpa only [sum_const,smul_eq_mul] using
    Finset.sum_le_sum (s:=scales H t) (fun _ hs => double_at g hs)

/-- The excluded prime powers are at least H^(5/2). -/
lemma bad_power (big : 10000 ≤ H) (hp : p.Prime) (hle : p ≤ H) :
    100*(H*H) ≤ badPower H p := by
  have he : 1 ≤ Nat.log p H := Nat.le_log_of_pow_le hp.one_lt (by simpa)
  have h := Nat.lt_pow_succ_log_self hp.one_lt H
  have w : H^5 ≤ (badPower H p)^2 := by
    apply (Nat.pow_le_pow_left h.le 5).trans
    unfold badPower
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have v : (100*(H*H))^2 ≤ (badPower H p)^2 := by
    apply le_trans _ w
    nlinarith only [Nat.mul_le_mul_right (H^4) big]
  exact le_of_not_gt (fun hr => v.not_gt (Nat.pow_lt_pow_left hr (by decide : (2:ℕ)≠0)))

def bad (t H : ℕ) : Finset ℕ :=
  (Ioc 0 H ×ˢ Ioc 0 (t/(100*(H*H)))).image (fun x => badPower H x.1 * x.2)

lemma bad_count (t H : ℕ) : 100*H*(bad t H).card ≤ t := by
  unfold bad
  apply le_trans (Nat.mul_le_mul_left _ card_image_le)
  rw [card_product,Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero,Nat.sub_zero,
    ← mul_assoc, mul_assoc 100 H H]
  exact Nat.mul_div_le _ _

lemma bad_mem (big : 10000 ≤ H) (hp : p.Prime) (hp' : p ≤ H)
    (hd : badPower H p ∣ a) (ha : 0 < a) (ht : a ≤ t) : a ∈ bad t H := by
  obtain ⟨b,rfl⟩ := hd
  have hb : 0 < b := Nat.pos_of_mul_pos_left ha
  have h : b ≤ t/(100*(H*H)) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact (Nat.mul_le_mul_right _ (bad_power big hp hp')).trans ht
  exact mem_image.mpr ⟨(p,b),mem_product.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hp'⟩,
    mem_Ioc.mpr ⟨hb,h⟩⟩,rfl⟩

end Diameter250.Cover
