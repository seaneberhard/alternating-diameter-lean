import Reduction.Radii

noncomputable section -- Babai.DyadicIndex
/-! Integer scales for the first and second large prime factors. -/

open Finset
namespace Babai.Lengths
variable {N H P S p q z a b u v : ℕ}

open Classical in
def scales (H N : ℕ) := (Ico H N).filter Scale

lemma in_scales : P ∈ scales H N ↔ H ≤ P ∧ P < N ∧ Scale P := by
  simp only [scales,mem_filter,mem_Ico,and_assoc]

lemma scale_of_prime (hH : Scale H) (hp : H < p) (hp' : p ≤ N) :
    ∃ P ∈ scales H N, P < p ∧ p ≤ 2*P := by
  let P := 2^Nat.log 2 (p-1)
  have hpos := hH.pos
  have hP : P ≤ p-1 := Nat.pow_log_le_self _ (by omega)
  have hsc : Scale P := ⟨_,rfl⟩
  have hle : H ≤ P := by
    obtain ⟨i,hi⟩ := hH
    rw [hi]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) (by omega))
  have hbig : p-1 < 2*P := by
    unfold P
    rw [mul_comm,←pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  exact ⟨P,in_scales.mpr ⟨hle,by omega,hsc⟩,by omega,by omega⟩

lemma scale_order (hP : Scale P) (hS : Scale S) (hp : P < p) (hq : q ≤ 2*S)
    (hpq : p ≤ q) : P ≤ S := by
  by_contra! h
  have := hS.double hP h
  omega

lemma scales_card (H N : ℕ) : (scales H N).card ≤ Nat.log 2 N + 1 := by
  have hs : scales H N ⊆ (range (Nat.log 2 N + 1)).image (fun i => 2^i) := by
    intro P hP
    obtain ⟨_,hN,i,rfl⟩ := in_scales.mp hP
    exact mem_image.mpr ⟨i,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hN.le)),rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

lemma scales_sum (H N : ℕ) : ∑ P ∈ scales H N, P ≤ 2*N := by
  let e : ℕ ↪ ℕ × ℕ := ⟨fun P => (P,1),fun _ _ h => congrArg Prod.fst h⟩
  have h := charge (S:=N) ((scales H N).map e) N (by
    intro t ht
    obtain ⟨P,hP,rfl⟩ := mem_map.mp ht
    obtain ⟨_,hN,hsc⟩ := in_scales.mp hP
    exact ⟨hsc,hN.le,one_pos,fun _ hp hd => (hp.not_dvd_one hd).elim,
      show P*1 ≤ N by omega⟩)
  rw [sum_map] at h
  exact h

open Classical in
def pairs (N H S : ℕ) : Finset (ℕ × ℕ) :=
  ((scales H N) ×ˢ Ioc 0 N).filter (fun t => t.1 ≤ S ∧ Rough S t.2 ∧ t.1*S*t.2 ≤ N)

lemma in_pairs : (P,z) ∈ pairs N H S ↔
    P ∈ scales H N ∧ (0 < z ∧ z ≤ N) ∧ P ≤ S ∧ Rough S z ∧ P*S*z ≤ N := by
  simp only [pairs,mem_filter,mem_product,mem_Ioc,and_assoc]

lemma pairs_sum (N H : ℕ) (hS : 0 < S) : S * ∑ t ∈ pairs N H S, t.1 ≤ 2*N := by
  have h := charge (S:=S) (pairs N H S) (N/S) (by
    rintro ⟨P,z⟩ ht
    obtain ⟨hp,hz,hps,hr,hn⟩ := in_pairs.mp ht
    rw [mul_right_comm] at hn
    exact ⟨(in_scales.mp hp).2.2,hps,hz.1,hr,(Nat.le_div_iff_mul_le hS).mpr hn⟩)
  apply le_trans (Nat.mul_le_mul_left S h)
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _)

end Babai.Lengths
end

noncomputable section -- Babai.Primes
/-! Central binomial coefficients control both small prime powers and the cost of a batch. -/

open Finset
namespace Babai.Lengths
variable {N H P S p q z a b u v : ℕ}

lemma central_carry (hp : p.Prime) {i : ℕ} (hi : 0 < i)
    (h1 : a < p^i) (h2 : p^i ≤ a+a) :
    1 ≤ ((a+a).choose a).factorization p := by
  have hc := Nat.le_log_of_pow_le hp.one_lt h2
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  apply Finset.card_pos.mpr
  refine ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,by omega⟩,?_⟩⟩
  rwa [Nat.mod_eq_of_lt h1]

lemma interval_product (T : Finset ℕ)
    (h : ∀ p ∈ T, p.Prime ∧ P < p ∧ p ≤ P+P) : ∏ p ∈ T, p ≤ 2^(2*P) := by
  have hd : (∏ p ∈ T, p) ∣ (P+P).choose P := by
    refine Finset.prod_primes_dvd _ (fun p hp => (h p hp).1.prime) ?_
    intro p hp
    obtain ⟨hp,h₁,h₂⟩ := h p hp
    apply (hp.dvd_iff_one_le_factorization (Nat.choose_ne_zero (by omega))).mpr
    exact central_carry hp (i:=1) one_pos (by simpa using h₁) (by simpa using h₂)
  rw [two_mul]
  exact (Nat.le_of_dvd (Nat.choose_pos (by omega)) hd).trans (Nat.choose_le_two_pow _ _)

/-- A multiple of all integers up to H, specified by its prime valuations. -/
def CoversPowers (H u : ℕ) : Prop :=
  ∀ p, p.Prime → Nat.log p H ≤ u.factorization p

lemma cover_double (ha : 0 < a) (hu : 0 < u) (h : CoversPowers a u) :
    CoversPowers (a+a) (u*(a+a).choose a) := by
  intro p hp
  have hpos := Nat.choose_pos (show a ≤ a+a by omega)
  rw [Nat.factorization_mul hu.ne' hpos.ne',Finsupp.add_apply]
  by_cases hl : Nat.log p (a+a) ≤ Nat.log p a
  · exact le_trans (hl.trans (h p hp)) (Nat.le_add_right _ _)
  have h1 : a < p^Nat.log p (a+a) :=
    lt_of_not_ge fun h' => hl (Nat.le_log_of_pow_le hp.one_lt h')
  have h2 := Nat.pow_log_le_self p (by omega : a+a ≠ 0)
  have hc := central_carry hp (by omega) h1 h2
  have hlarge : a+a < p^(Nat.log p a+1+1) := by
    rw [pow_succ]
    have hd := Nat.lt_pow_succ_log_self hp.one_lt a
    rw [Nat.succ_eq_add_one] at hd
    exact lt_of_lt_of_le (by omega : a+a < p^(Nat.log p a + 1)*2)
      (Nat.mul_le_mul_left _ hp.two_le)
  have hb := Nat.log_lt_of_lt_pow (by omega : a+a ≠ 0) hlarge
  have := h p hp
  omega

theorem cover_exists (hH : Scale H) :
    ∃ u, 0 < u ∧ u ≤ 2^(2*H) ∧ CoversPowers H u := by
  obtain ⟨i,rfl⟩ := hH
  induction i with
  | zero =>
    refine ⟨1,by decide,by decide,fun p hp => ?_⟩
    rw [pow_zero,Nat.log_of_lt hp.one_lt]
    exact Nat.zero_le _
  | succ i ih =>
    obtain ⟨u,hu,hb,h⟩ := ih
    rw [pow_succ,mul_two]
    have hpos := Nat.choose_pos (show 2^i ≤ 2^i+2^i from Nat.le_add_right _ _)
    refine ⟨_,Nat.mul_pos hu hpos,?_,cover_double (by positivity) hu h⟩
    rw [mul_add,pow_add,two_mul (2^i)]
    rw [two_mul] at hb
    exact Nat.mul_le_mul hb (Nat.choose_le_two_pow _ _)

def Smooth (H u : ℕ) : Prop := ∀ p, p.Prime → p ∣ u → p ≤ H

lemma smooth_rough (H : ℕ) (ha : 0 < a) :
    ∃ u v, 0 < u ∧ 0 < v ∧ Smooth H u ∧ Rough H v ∧ u*v=a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases hv : Rough H a
    · refine ⟨1,a,one_pos,ha,?_,hv,one_mul _⟩
      exact fun p hp h => (hp.not_dvd_one h).elim
    unfold Rough at hv
    push Not at hv
    obtain ⟨p,hp,hd,hpH⟩ := hv
    have hap : 0 < a/p := Nat.div_pos (Nat.le_of_dvd ha hd) hp.pos
    obtain ⟨u,v,hu,hv,hs,hr,e⟩ := ih (a/p) (Nat.div_lt_self ha hp.one_lt) hap
    refine ⟨p*u,v,Nat.mul_pos hp.pos hu,hv,?_,hr,?_⟩
    · intro q hq hqu
      rcases hq.dvd_mul.mp hqu with hqp | hqu
      · exact (Nat.le_of_dvd hp.pos hqp).trans hpH
      · exact hs q hq hqu
    · rw [mul_assoc,e,Nat.mul_div_cancel' hd]

def badPower (H p : ℕ) : ℕ := p^(4*Nat.log p H+1)

lemma bad_large (hp : p.Prime) (hle : p ≤ H) : H^2 < badPower H p := by
  have he : 1 ≤ Nat.log p H := Nat.le_log_of_pow_le hp.one_lt (by simpa)
  have h := Nat.lt_pow_succ_log_self hp.one_lt H
  apply lt_of_lt_of_le (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0))
  rw [←pow_mul]
  exact Nat.pow_le_pow_right hp.pos (by omega)

lemma bad_dvd (h : CoversPowers H a) (ha : 0 < a) (hu : 0 < u) (hs : Smooth H u)
    (hbad : ¬ u ∣ a^4) : ∃ p, p.Prime ∧ p ≤ H ∧ badPower H p ∣ u := by
  rw [←Nat.factorization_prime_le_iff_dvd hu.ne' (by positivity)] at hbad
  push Not at hbad
  obtain ⟨p,hp,hp'⟩ := hbad
  have hd : p ∣ u := (hp.dvd_iff_one_le_factorization hu.ne').mpr (by omega)
  refine ⟨p,hp,hs _ hp hd,(hp.pow_dvd_iff_le_factorization hu.ne').mpr ?_⟩
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hp'
  have := h p hp
  omega

end Babai.Lengths
end

noncomputable section -- Babai.Batches
/-! Batch by an inclusion-minimal subfamily whose product reaches the target. -/

open Finset
namespace Babai.Lengths
variable {N H P S p q z a b u v : ℕ}

lemma batches (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) {M : ℕ} (hM : 1 < M) :
    ∃ D : Finset ℕ, M^D.card ≤ M * ∏ p ∈ T, p ∧
      ∀ p ∈ T, ∃ b ∈ D, 0 < b ∧ p ∣ b ∧ b ≤ M*p := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have hpos := Finset.prod_pos (f:=fun p => p) hT
    by_cases hs : ∏ p ∈ T, p ≤ M
    · refine ⟨{∏ p ∈ T, p},?_,fun p hp => ⟨_,mem_singleton_self _,hpos,
        dvd_prod_of_mem (fun p => p) hp,hs.trans (Nat.le_mul_of_pos_right _ (hT _ hp))⟩⟩
      rw [card_singleton,pow_one]
      exact Nat.le_mul_of_pos_right _ hpos
    let U := T.powerset.filter (fun A => M ≤ ∏ p ∈ A, p)
    have hu : T ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),
      (lt_of_not_ge hs).le⟩
    obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image U Finset.card ⟨T,hu⟩
    obtain ⟨hsA,hM'⟩ := mem_filter.mp hA
    have hsub := mem_powerset.mp hsA
    have hne : A.Nonempty := by
      by_contra hex
      rw [Finset.not_nonempty_iff_eq_empty.mp hex,prod_empty] at hM'
      exact hM.not_ge hM'
    have hss := Finset.sdiff_ssubset hsub hne
    obtain ⟨D,hD,hcov⟩ := ih _ hss (fun p hp => hT p (hss.1 hp))
    refine ⟨insert (∏ p ∈ A, p) D,?_,?_⟩
    · apply le_trans (Nat.pow_le_pow_right (by omega : 0 < M) (card_insert_le _ _))
      rw [pow_succ,← prod_sdiff (f:=fun p => p) hsub, ←mul_assoc]
      exact Nat.mul_le_mul hD hM'
    intro p hp
    by_cases h : p ∈ A
    · refine ⟨_,mem_insert_self _ _,(by omega : 0 < M).trans_le hM',
        dvd_prod_of_mem (fun p => p) h,?_⟩
      have hsmall : (∏ a ∈ A.erase p, a) < M := by
        by_contra! hbig
        have h' : A.erase p ∈ U := mem_filter.mpr
          ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),hbig⟩
        exact (Finset.card_lt_card (erase_ssubset h)).not_ge (hmin _ h')
      rw [← Finset.prod_erase_mul A (fun p => p) h]
      exact Nat.mul_le_mul_right _ hsmall.le
    obtain ⟨b,hb,hb'⟩ := hcov p (mem_sdiff.mpr ⟨hp,h⟩)
    exact ⟨b,mem_insert_of_mem hb,hb'⟩

theorem prime_batches (h : H ≤ P) (hH : 0 < H) :
    ∃ D : Finset ℕ, H*D.card ≤ 2*P ∧
      ∀ p, p.Prime → P < p → p ≤ 2*P →
        ∃ b ∈ D, 0 < b ∧ p ∣ b ∧ b ≤ 2^(2*H)*p := by
  let T := (Ioc P (2*P)).filter Nat.Prime
  have hT : ∀ p ∈ T, 0 < p := fun _ hp => (mem_filter.mp hp).2.pos
  have hb : ∏ p ∈ T, p ≤ 2^(2*P) := by
    apply interval_product
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    rw [two_mul] at hi
    exact ⟨hp,mem_Ioc.mp hi⟩
  obtain ⟨D,hcard,hcov⟩ := batches T hT
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (show 2*H ≠ 0 by omega))
  refine ⟨D,?_,fun p hp h1 h2 => hcov p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,h2⟩,hp⟩)⟩
  have hh := hcard.trans (Nat.mul_le_mul_left _ hb)
  rw [←pow_mul,←pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at hh
  rw [mul_assoc] at hh
  omega

end Babai.Lengths
end

noncomputable section -- Babai.Moduli
/-! A finite set of candidate common multiples and its cardinality. -/

open Finset
namespace Babai.Lengths
variable {N H P S p q z a b u v : ℕ}

structure Data (H : ℕ) where
  dyadic : Scale H
  L : ℕ
  pos : 0 < L
  small : L ≤ 2^(2*H)
  powers : CoversPowers H L
  D : ℕ → Finset ℕ
  count : ∀ P, H ≤ P → H*(D P).card ≤ 2*P
  cover : ∀ P, H ≤ P → ∀ p, p.Prime → P < p → p ≤ 2*P →
    ∃ b ∈ D P, 0 < b ∧ p ∣ b ∧ b ≤ 2^(2*H)*p

lemma data_exists (hH : Scale H) : Nonempty (Data H) := by
  obtain ⟨L,hL,hL',hp⟩ := cover_exists hH
  have hD (P : ℕ) : ∃ D : Finset ℕ, H ≤ P → H*D.card ≤ 2*P ∧
      ∀ p, p.Prime → P < p → p ≤ 2*P → ∃ b ∈ D, 0 < b ∧ p ∣ b ∧ b ≤ 2^(2*H)*p := by
    by_cases h : H ≤ P
    · obtain ⟨D,hD⟩ := prime_batches h hH.pos
      exact ⟨D,fun _ => hD⟩
    exact ⟨∅,fun hp => (h hp).elim⟩
  choose D hD using hD
  exact ⟨⟨hH,L,hL,hL',hp,D,fun P h => (hD P h).1,fun P h => (hD P h).2⟩⟩

def exceptions (N H : ℕ) :=
  (Ioc 0 H ×ˢ Ioc 0 (N/(H*H))).image (fun x => badPower H x.1 * x.2)

lemma exceptions_size (N H : ℕ) : H*(exceptions N H).card ≤ N := by
  unfold exceptions
  apply le_trans (Nat.mul_le_mul_left _ card_image_le)
  rw [card_product,Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero,Nat.sub_zero,←mul_assoc]
  exact Nat.mul_div_le _ _

namespace Data

variable (d : Data H)

def Q := d.L^4

lemma Qpos : 0 < d.Q := pow_pos d.pos _

lemma Qle : d.Q ≤ 2^(8*H) := by
  apply le_trans (Nat.pow_le_pow_left d.small 4)
  rw [←pow_mul,show 2*H*4=8*H by ring]

def single (N : ℕ) := (scales H N).biUnion (fun P => (d.D P).image (fun b => d.Q*b))

def doubleAt (N S : ℕ) :=
  (pairs N H S).biUnion (fun t =>
    (d.D t.1 ×ˢ d.D S).image (fun x => d.Q*t.2*x.1*x.2))

def double (N : ℕ) := (scales H N).biUnion (d.doubleAt N)

def moduli (N : ℕ) : Finset ℕ :=
  insert d.Q (exceptions N H ∪ d.single N ∪ d.double N)

lemma single_size (N : ℕ) : H*(d.single N).card ≤ 4*N := by
  unfold single
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [mul_sum]
  refine le_trans (b:=∑ P ∈ scales H N, 2*P) ?_ ?_
  · exact sum_le_sum fun P hP => (Nat.mul_le_mul_left H card_image_le).trans
      (d.count P (in_scales.mp hP).1)
  · rw [←mul_sum]
    linarith only [scales_sum H N]

lemma doubleAt_size (N : ℕ) (hS : S ∈ scales H N) :
    H*H*(d.doubleAt N S).card ≤ 8*N := by
  unfold doubleAt
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [mul_sum]
  apply le_trans (b:=∑ t ∈ pairs N H S, 4*S*t.1)
  · apply sum_le_sum
    rintro ⟨P,z⟩ ht
    obtain ⟨hp,_⟩ := in_pairs.mp ht
    apply le_trans (Nat.mul_le_mul_left _ card_image_le)
    rw [card_product]
    change H*H*((d.D P).card * (d.D S).card) ≤ 4*S*P
    rw [mul_mul_mul_comm H H]
    apply le_trans (Nat.mul_le_mul (d.count P (in_scales.mp hp).1)
      (d.count S (in_scales.mp hS).1))
    exact le_of_eq (by ring)
  · rw [←mul_sum,mul_assoc]
    linarith only [pairs_sum N H (in_scales.mp hS).2.2.pos]

lemma double_size (N : ℕ) : H*H*(d.double N).card ≤ (scales H N).card*(8*N) := by
  unfold double
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [mul_sum]
  simpa only [sum_const,smul_eq_mul] using
    Finset.sum_le_sum (s:=scales H N) (fun S hS => d.doubleAt_size N hS)

theorem size (hN : H ≤ N) :
    H*H*(d.moduli N).card ≤ (6*H+8*(scales H N).card)*N := by
  have hc : (d.moduli N).card ≤
      (exceptions N H).card+(d.single N).card+(d.double N).card+1 := by
    refine (card_insert_le _ _).trans ?_
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) 1
  apply le_trans (Nat.mul_le_mul_left (H*H) hc)
  linarith only [Nat.mul_le_mul_left H hN,Nat.mul_le_mul_left H (exceptions_size N H),
    Nat.mul_le_mul_left H (d.single_size N),d.double_size N]

end Data
end Babai.Lengths
end

noncomputable section -- Babai.CoverNumbers
/-! Every input divides a small candidate, including repeated large primes. -/

open Finset
namespace Babai.Lengths
variable {N H P S p q z a b u v : ℕ}

lemma exceptional {m : ℕ} (hp : p.Prime) (hp' : p ≤ H) (hd : badPower H p ∣ m)
    (hm : 0 < m) (hn : m ≤ N) : m ∈ exceptions N H := by
  obtain ⟨b,rfl⟩ := hd
  have hb : 0 < b := Nat.pos_of_mul_pos_left hm
  have hH : 0 < H := hp.pos.trans_le hp'
  have hsmall : b ≤ N/(H*H) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm,←sq]
    exact (Nat.mul_le_mul_right _ (bad_large hp hp').le).trans hn
  exact mem_image.mpr ⟨(p,b),mem_product.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hp'⟩,
    mem_Ioc.mpr ⟨hb,hsmall⟩⟩,rfl⟩

lemma two_primes (hv : 0 < v) (h1 : v ≠ 1) (h2 : ¬v.Prime) (hr : Rough H v) :
    ∃ p q z, p.Prime ∧ q.Prime ∧ H < p ∧ p ≤ q ∧ 0 < z ∧
      (∀ r, r.Prime → r ∣ z → q ≤ r) ∧ p*q*z = v := by
  let p := v.minFac
  have hp : p.Prime := Nat.minFac_prime h1
  have hdp : p ∣ v := Nat.minFac_dvd v
  obtain ⟨b,hb⟩ := hdp
  have hb' : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ hv : 0 < p*b)
  have hb1 : b ≠ 1 := by
    intro he
    rw [he,mul_one] at hb
    exact h2 (hb.symm ▸ hp)
  let q := b.minFac
  have hq : q.Prime := Nat.minFac_prime hb1
  have hdq : q ∣ b := Nat.minFac_dvd b
  obtain ⟨z,hz⟩ := hdq
  have hqv : q ∣ v := by rw [hb,hz]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  refine ⟨p,q,z,hp,hq,hr p hp (Nat.minFac_dvd _),Nat.minFac_le_of_dvd hq.two_le hqv,
    Nat.pos_of_mul_pos_left (hz ▸ hb' : 0 < q*z),?_,?_⟩
  · intro r hr h
    exact Nat.minFac_le_of_dvd hr.two_le (by rw [hz];exact dvd_mul_of_dvd_right h _)
  · rw [mul_assoc,←hz,hb]

namespace Data

variable (d : Data H)

def Served (N m : ℕ) := ∃ b ∈ d.moduli N, 0 < b ∧ m ∣ b ∧ b ≤ 2^(12*H)*N

lemma serve_prime (hu : u ∣ d.Q) (hp : p.Prime) (hlo : H < p) (hi : p ≤ N) :
    d.Served N (u*p) := by
  obtain ⟨P,hP,hP1,hP2⟩ := scale_of_prime d.dyadic hlo hi
  obtain ⟨b,hb,hb0,hpb,hb'⟩ := d.cover P (in_scales.mp hP).1 p hp hP1 hP2
  have hs : d.Q*b ∈ d.single N :=
    mem_biUnion.mpr ⟨P,hP,mem_image.mpr ⟨b,hb,rfl⟩⟩
  refine ⟨d.Q*b,mem_insert_of_mem (mem_union_left _ (mem_union_right _ hs)),
    Nat.mul_pos d.Qpos hb0,mul_dvd_mul hu hpb,?_⟩
  refine (Nat.mul_le_mul d.Qle hb').trans ?_
  rw [←mul_assoc,←pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hi

lemma serve_double (hu : u ∣ d.Q) (hp : p.Prime) (hq : q.Prime) (hlo : H < p)
    (hpq : p ≤ q) (hz : 0 < z) (hr : ∀ r, r.Prime → r ∣ z → q ≤ r) (hi : p*q*z ≤ N) :
    d.Served N (u*(p*q*z)) := by
  have hv : 0 < p*q*z := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hz
  have hq' := (Nat.le_of_dvd hv
    (dvd_mul_of_dvd_left (dvd_mul_left q p) z)).trans hi
  have hz' := (Nat.le_of_dvd hv (dvd_mul_left z _)).trans hi
  obtain ⟨P,hP,hP1,hP2⟩ := scale_of_prime d.dyadic hlo (hpq.trans hq')
  obtain ⟨S,hS,hS1,hS2⟩ := scale_of_prime d.dyadic (hlo.trans_le hpq) hq'
  obtain ⟨b,hb,hb0,hpb,hb'⟩ := d.cover P (in_scales.mp hP).1 p hp hP1 hP2
  obtain ⟨c,hc,hc0,hqc,hc'⟩ := d.cover S (in_scales.mp hS).1 q hq hS1 hS2
  have hps := scale_order (in_scales.mp hP).2.2 (in_scales.mp hS).2.2 hP1 hS2 hpq
  have ht : (P,z) ∈ pairs N H S := in_pairs.mpr
    ⟨hP,⟨hz,hz'⟩,hps,fun r h hd => hS1.trans_le (hr r h hd),
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hP1.le hS1.le)).trans hi⟩
  have he : d.Q*z*b*c ∈ d.double N := mem_biUnion.mpr
    ⟨S,hS,mem_biUnion.mpr ⟨(P,z),ht,mem_image.mpr
      ⟨(b,c),mem_product.mpr ⟨hb,hc⟩,rfl⟩⟩⟩
  refine ⟨_,mem_insert_of_mem (mem_union_right _ he),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos d.Qpos hz) hb0) hc0,?_,?_⟩
  · rw [show d.Q*z*b*c = d.Q*(b*c*z) by ring]
    exact mul_dvd_mul hu (mul_dvd_mul (mul_dvd_mul hpb hqc) dvd_rfl)
  · refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right z d.Qle) hb') hc').trans ?_
    apply le_trans _ (Nat.mul_le_mul_left _ hi)
    rw [show 12*H=8*H+2*H+2*H by ring,pow_add,pow_add]
    exact le_of_eq (by ring)

theorem serve (ha : 0 < a) (hN : a ≤ N) : d.Served N a := by
  obtain ⟨u,v,hu,hv,hs,hr,he⟩ := smooth_rough H ha
  have hlo : v ≤ N := (Nat.le_mul_of_pos_left v hu).trans (he.le.trans hN)
  by_cases hbad : ¬ u ∣ d.Q
  · obtain ⟨p,hp,hp',hd⟩ := bad_dvd d.powers d.pos hu hs hbad
    have ht : badPower H p ∣ a := he ▸ dvd_mul_of_dvd_left hd v
    have hl := exceptional hp hp' ht ha hN
    exact ⟨a,mem_insert_of_mem (mem_union_left _ (mem_union_left _ hl)),
      ha,dvd_rfl,hN.trans (Nat.le_mul_of_pos_left _ (by positivity))⟩
  have hd := not_not.mp hbad
  rw [←he]
  by_cases h1 : v=1
  · rw [h1,mul_one]
    refine ⟨_,mem_insert_self _ _,d.Qpos,hd,d.Qle.trans ?_⟩
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 8*H ≤ 12*H))
      (Nat.le_mul_of_pos_right _ (ha.trans_le hN))
  by_cases h2 : v.Prime
  · exact d.serve_prime hd h2 (hr _ h2 dvd_rfl) hlo
  obtain ⟨p,q,z,hp,hq,hH,hpq,hz,hr',hz'⟩ := two_primes hv h1 h2 hr
  rw [←hz']
  exact d.serve_double hd hp hq hH hpq hz hr' (hz'.le.trans hlo)

end Data
end Babai.Lengths
end

noncomputable section -- Babai.CountLengths
/-! Calibration of the dyadic cut and conversion of the integer counts. -/

open Finset
namespace Babai.Lengths
variable {N H P S p q z a b u v : ℕ}

open Real
variable {ε L : ℝ}

lemma log_two_low : (1:ℝ)/2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  exact h

lemma log_two_high : log 2 ≤ 9/10 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < √(2:ℝ))
  rw [Real.log_sqrt (by norm_num)] at h
  have h' : √(2:ℝ) ≤ 29/20 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith

lemma select_scale (h : 12*log 2 ≤ L) :
    ∃ H : ℕ, Scale H ∧ 12*H*log 2 ≤ L ∧ L < 24*H*log 2 := by
  have hp : 0 < 12*log 2 := by linarith [log_two_low]
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near ((one_le_div hp).mpr h) (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hp] at hi
  rw [div_lt_iff₀ hp,pow_succ] at hj
  refine ⟨2^i,⟨i,rfl⟩,?_⟩
  push_cast
  constructor <;> linarith only [hi,hj]

lemma log_nat_bound (hN : 0 < N) : (Nat.log 2 N:ℝ)*log 2 ≤ log (N:ℝ) := by
  rw [←Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.pow_log_le_self 2 hN.ne'

lemma count_scales (hN : 0 < N) (hH : Scale H) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : ε*log (N:ℝ) < 24*H*log 2) :
    ε*(scales H N).card ≤ 25*H := by
  have hc : ((scales H N).card:ℝ) ≤ Nat.log 2 N + (1:ℝ) := by exact_mod_cast scales_card H N
  have hl' : ε*(Nat.log 2 N:ℝ) ≤ 24*H := by
    apply le_of_mul_le_mul_right _ (by linarith [log_two_low] : 0 < log 2)
    linarith only [hl,mul_le_mul_of_nonneg_left (log_nat_bound hN) he.le]
  have hp : (1:ℝ) ≤ H := Nat.one_le_cast.mpr hH.pos
  linarith only [hl',hp,he',mul_le_mul_of_nonneg_left hc he.le]

lemma card_budget {M D : ℝ} (hN : 0 < M) (hL : 0 < L)
    (hH : 0 < (H:ℝ)) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : ε*L < 24*H*log 2) (hs : ε*D ≤ 25*H)
    {c : ℝ} (hc : 0 ≤ c) (h : (H:ℝ)*H*c ≤ (6*H+8*D)*M) :
    c ≤ 4800/ε^2*M/L := by
  have h22 : ε*L ≤ 22*H := by
    linarith only [hl,hH,mul_le_mul_of_nonneg_left log_two_high hH.le]
  have h206 : ε*H*c ≤ 206*M := by
    apply le_of_mul_le_mul_left _ hH
    have ha : ε*(6*H+8*D) ≤ 206*H := by
      linarith only [hs,mul_le_mul_of_nonneg_right he' hH.le]
    linarith only [mul_le_mul_of_nonneg_left h he.le,mul_le_mul_of_nonneg_right ha hN.le]
  rw [le_div_iff₀ hL,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < ε^2)]
  linarith only [mul_le_mul_of_nonneg_right h22 (mul_nonneg he.le hc),h206,hN]

lemma hard_case (hn : 2 ≤ N) (he : 0 < ε) (he' : ε ≤ 1)
    (h : 12*log 2 ≤ ε*log (N:ℝ)) :
    ∃ F : Finset ℕ, (F.card:ℝ) ≤ 4800/ε^2*N/log (N:ℝ) ∧
      ∀ a ∈ Ioc 0 N, ∃ b ∈ F, 0 < b ∧ a ∣ b ∧ (b:ℝ) ≤ (N:ℝ)^(1+ε) := by
  obtain ⟨H,hH,hlo,hhi⟩ := select_scale h
  have hn' : 1 < (N:ℝ) := Nat.one_lt_cast.mpr hn
  have hn0 := zero_lt_one.trans hn'
  have hL := Real.log_pos hn'
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr hH.pos
  have hHN : (H:ℝ) ≤ N := by
    linarith only [hp,hlo,mul_le_mul_of_nonneg_left log_two_low hp.le,
      mul_le_mul_of_nonneg_right he' hL.le,Real.log_le_sub_one_of_pos hn0]
  obtain ⟨d⟩ := data_exists hH
  refine ⟨d.moduli N,?_,?_⟩
  · apply card_budget hn0 hL hp he he' hhi (count_scales (by omega) hH he he' hhi)
      (Nat.cast_nonneg _)
    exact_mod_cast d.size (Nat.cast_le.mp hHN)
  intro a ha
  obtain ⟨ha,ha'⟩ := mem_Ioc.mp ha
  obtain ⟨b,hb,hb0,hd,hb'⟩ := d.serve ha ha'
  refine ⟨b,hb,hb0,hd,(Nat.cast_le.mpr hb').trans ?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Real.rpow_add hn0,Real.rpow_one,mul_comm (N:ℝ)]
  apply mul_le_mul_of_nonneg_right _ hn0.le
  rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hn0 _),
    Real.log_pow,Real.log_rpow hn0]
  push_cast
  exact hlo

end Babai.Lengths
end
