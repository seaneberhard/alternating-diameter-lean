import Six.CycleFilter
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
A divisor cover for the shortened interval, paper.tex, lines 73–91.

We take the fourth power of the least common multiple instead of the second.
This gives the same order of magnitude and a short proof of the exceptional
count. Each batch of primes uses a logarithm to base 4^(2J) of the primorial.
Numbering the batches from 1 puts every pair of large prime factors into
a row, including repeated factors. We use the elementary factorisation and
row arguments of Reduction/Groups, Reduction/Radii and Improved/RoughRow,
and adapt the prime product bound from Improved/Bin.
-/

noncomputable section
open Finset Real
namespace Six.CycleDivisorCover
open Classical

variable {H S T N p q a b u v z A i j : ℕ}

def Rough (S z : ℕ) : Prop := ∀ p, p.Prime → p ∣ z → S < p

lemma Rough.coprime (hz : Rough S z) (ha : 0 < a) (ha' : a ≤ S) : a.Coprime z :=
  Nat.coprime_of_dvd fun p hp hd hd' => (hz p hp hd').not_ge ((Nat.le_of_dvd ha hd).trans ha')

lemma recover {y : ℕ} (hz : Rough S z) (hy : Rough S y)
    (ha : a ∈ Ioc 0 S) (hb : b ∈ Ioc 0 S) (he : a*z=b*y) : a = b ∧ z = y := by
  rw [mem_Ioc] at ha hb
  have hab : a ∣ b := (hy.coprime ha.1 ha.2).dvd_of_dvd_mul_right (he ▸ dvd_mul_right a z)
  have hba : b ∣ a := (hz.coprime hb.1 hb.2).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right b y)
  have hab' := Nat.dvd_antisymm hab hba
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left ha.1 he⟩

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

lemma bad_dvd (hu : 0 < u) (hs : Smooth H u)
    (hbad : ¬ u ∣ (Nat.lcmUpto H)^4) : ∃ p, p.Prime ∧ p ≤ H ∧ badPower H p ∣ u := by
  have hpos := Nat.lcmUpto_pos H
  rw [←Nat.factorization_prime_le_iff_dvd hu.ne' (by positivity)] at hbad
  push Not at hbad
  obtain ⟨p,hp,hp'⟩ := hbad
  have hd : p ∣ u := (hp.dvd_iff_one_le_factorization hu.ne').mpr (by omega)
  refine ⟨p,hp,hs _ hp hd,(hp.pow_dvd_iff_le_factorization hu.ne').mpr ?_⟩
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_lcmUpto H hp] at hp'
  exact hp'

def exceptions (N H : ℕ) :=
  (Ioc 0 H ×ˢ Ioc 0 (N/(H*H))).image (fun x => badPower H x.1 * x.2)

lemma exceptions_size (N H : ℕ) : H*(exceptions N H).card ≤ N := by
  unfold exceptions
  apply le_trans (Nat.mul_le_mul_left _ card_image_le)
  rw [card_product,Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero,Nat.sub_zero,←mul_assoc]
  exact Nat.mul_div_le _ _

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

variable {t : ℕ}

def slot (A p : ℕ) := Nat.log (4^(2*A)) (primorial p)
def tray (A t i : ℕ) := (Ioc 0 t).filter (fun p => p.Prime ∧ slot A p = i)
def batch (A t i : ℕ) := ∏ p ∈ tray A t i, p

lemma slot_mono (h : p ≤ q) : slot A p ≤ slot A q :=
  Nat.log_mono_right (primorial_mono h)

lemma slot_lt (hp : 0 < p) : slot A p * (2*A) < p := by
  have h := Nat.pow_log_le_self (4^(2*A)) (primorial_pos p).ne'
  have h' : 4 ^ (2*A * slot A p) < (4:ℕ) ^ p := by
    rw [pow_mul]
    exact h.trans_lt (primorial_lt_four_pow p hp.ne')
  rw [mul_comm]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (4:ℕ))).mp h'

lemma batch_index (hp : 2*A < p) : (slot A p+1)*A < p := by
  have base := slot_lt (A:=A) (Nat.zero_le _ |>.trans_lt hp)
  by_cases hz : slot A p = 0
  · rw [hz,zero_add,one_mul]
    omega
  exact lt_of_le_of_lt (by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right A (by omega)) base

lemma serve_batch (_ha : 0 < A) (hp : p.Prime) (ht : p ≤ t) :
    0 < batch A t (slot A p) ∧ p ∣ batch A t (slot A p) ∧
    batch A t (slot A p) ≤ 4^(2*A) * p := by
  let T := tray A t (slot A p)
  have h : p ∈ T := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,ht⟩,hp,rfl⟩
  refine ⟨prod_pos (fun _ hx => (mem_filter.mp hx).2.1.pos),dvd_prod_of_mem _ h,?_⟩
  have ne : T.Nonempty := ⟨p,h⟩
  let x := T.min' ne
  let y := T.max' ne
  have h1 := T.min'_mem ne
  have h2 := T.max'_mem ne
  have xi : slot A x = slot A p := (mem_filter.mp h1).2.2
  have yi : slot A y = slot A p := (mem_filter.mp h2).2.2
  have xy : x ≤ y := T.le_max' x h1
  have lo : (4^(2*A))^(slot A p) ≤ primorial x := by
    rw [←xi]; exact Nat.pow_log_le_self _ (primorial_pos x).ne'
  have hi : primorial y < (4^(2*A))^(slot A p)*4^(2*A) := by
    rw [←yi,←pow_succ]
    exact Nat.lt_pow_succ_log_self (one_lt_pow₀ (by decide : (1:ℕ)<4) (Nat.mul_pos (by decide : 0 < 2) _ha).ne') _
  have sub : T.erase x ⊆ (Ico (x+1) (x+(y-x)+1)).filter Nat.Prime := by
    intro r hr
    obtain ⟨hne,hr⟩ := mem_erase.mp hr
    have lo : x ≤ r := T.min'_le r hr
    have hi : r ≤ y := T.le_max' r hr
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),(mem_filter.mp hr).2.1⟩
  have dv := prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) sub
  have lower : primorial x * (∏ p ∈ T.erase x, p) ≤ primorial y := by
    apply Nat.le_of_dvd (primorial_pos y)
    have hh := primorial_add x (y-x)
    rw [Nat.add_sub_of_le xy] at hh dv
    rw [hh]
    exact Nat.mul_dvd_mul_left _ dv
  have bd : ∏ p ∈ T.erase x, p ≤ 4^(2*A) :=
    le_of_mul_le_mul_left
      (((Nat.mul_le_mul_right _ lo).trans lower).trans hi.le)
      (by positivity : 0 < (4^(2*A))^(slot A p))
  change (∏ p ∈ T, p) ≤ _
  rw [←prod_erase_mul T _ h1]
  exact Nat.mul_le_mul bd (T.min'_le p h)

attribute [irreducible] slot

def row (t A j : ℕ) :=
  (Ioc 0 j ×ˢ Ioc 0 t).filter
    (fun u => Rough (j*A) u.2 ∧ u.1*A*(j*A)*u.2 ≤ t)

lemma in_row : (i,z) ∈ row t A j ↔
    (0 < i ∧ i ≤ j) ∧ (0 < z ∧ z ≤ t) ∧ Rough (j*A) z ∧ i*A*(j*A)*z ≤ t := by
  simp only [row,mem_filter,mem_product,mem_Ioc,and_assoc]

lemma disjoint_slots {l : ℕ}
    (ha : a ∈ Ioc ((i-1)*A) (i*A)) (hb : a ∈ Ioc ((l-1)*A) (l*A)) :
    i = l := by
  rw [mem_Ioc] at ha hb
  rcases lt_trichotomy i l with h|h|h
  · exact ((ha.2.trans (Nat.mul_le_mul_right A (by omega : i ≤ l-1))).not_gt hb.1).elim
  · exact h
  · exact ((hb.2.trans (Nat.mul_le_mul_right A (by omega : l ≤ i-1))).not_gt ha.1).elim

lemma row_bound (hj : 0 < j) (hA : 0 < A) :
    (row t A j).card * A * (j*A) ≤ t := by
  let D (v : ℕ × ℕ) := Ioc ((v.1-1)*A) (v.1*A)
  let U := (row t A j).sigma D
  let f : (Σ _ : ℕ × ℕ, ℕ) → ℕ := fun x => x.2*x.1.2
  have hm : Set.MapsTo f (U : Set (Σ _ : ℕ × ℕ, ℕ)) (Ioc 0 (t/(j*A)) : Finset ℕ) := by
    rintro ⟨⟨i,z⟩,a⟩ hu
    obtain ⟨hi,hb⟩ := mem_sigma.mp hu
    obtain ⟨-,hz,-,he⟩ := in_row.mp hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
    refine mem_Ioc.mpr ⟨Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) hl) hz.1,
      (Nat.le_div_iff_mul_le (Nat.mul_pos hj hA)).mpr ?_⟩
    change a*z*(j*A) ≤ t
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)).trans he
  have hin : Set.InjOn f (U : Set (Σ _ : ℕ × ℕ, ℕ)) := by
    rintro ⟨⟨i,z⟩,a⟩ ha ⟨⟨l,y⟩,b⟩ hb he
    obtain ⟨hi,ha⟩ := mem_sigma.mp ha
    obtain ⟨hl,hb⟩ := mem_sigma.mp hb
    obtain ⟨hi,-,hz,-⟩ := in_row.mp hi
    obtain ⟨hl,-,hy,-⟩ := in_row.mp hl
    have aa := mem_Ioc.mp ha
    have bb := mem_Ioc.mp hb
    obtain ⟨ab,zy⟩ := recover hz hy (a:=a) (b:=b)
      (mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) aa.1,aa.2.trans (Nat.mul_le_mul_right _ hi.2)⟩)
      (mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) bb.1,bb.2.trans (Nat.mul_le_mul_right _ hl.2)⟩) he
    subst b y
    have il := disjoint_slots (A:=A) (i:=i) (l:=l) ha hb
    subst l
    rfl
  have hc := card_le_card_of_injOn f hm hin
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  refine (Nat.le_div_iff_mul_le (by positivity : 0 < j*A)).mp (le_trans ?_ hc)
  unfold U
  rw [card_sigma,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  rintro ⟨i,z⟩ hi
  have pos := (in_row.mp hi).1.1
  have hiA := Nat.le_mul_of_pos_left A pos
  change A ≤ (Ioc ((i-1)*A) (i*A)).card
  rw [Nat.card_Ioc,Nat.sub_mul,one_mul]
  omega

/-- Common factor for the small primes. -/
def common (J : ℕ) := (Nat.lcmUpto (2*J))^4

def overhead (J : ℕ) := common J * (4^(2*J))^2

def singles (J T : ℕ) :=
  (Ioc 0 (T/J)).image (fun i => common J * batch J T (i-1))

def paired (J T : ℕ) :=
  (Icc 1 T).biUnion fun j => (row T J j).image
    (fun s => common J * (batch J T (s.1-1) * batch J T (j-1) * s.2))

def candidates (J T : ℕ) :=
  insert (common J) ((exceptions T (2*J) ∪ singles J T) ∪ paired J T)

variable {J : ℕ}

lemma pair_member (hj : 0 < J) (hp : 2*J < p) (hpq : p ≤ q) (hz : 0 < z)
    (rough : ∀ r, r.Prime → r ∣ z → q ≤ r) (size : p*q*z ≤ T) :
    common J * (batch J T (slot J p) * batch J T (slot J q) * z) ∈ paired J T := by
  have pp : 0 < p := (Nat.zero_le _).trans_lt hp
  have pq : 0 < q := pp.trans_le hpq
  have hi := batch_index hp
  have hu := batch_index (hp.trans_le hpq)
  have ij := Nat.succ_le_succ (slot_mono (A := J) hpq)
  have dt : z ≤ T := (Nat.le_mul_of_pos_left z (Nat.mul_pos pp pq)).trans size
  have qt : q ≤ T := (Nat.le_mul_of_pos_left q pp).trans
    ((Nat.le_mul_of_pos_right _ hz).trans size)
  have jt : slot J q + 1 ≤ T := (Nat.le_mul_of_pos_right _ hj).trans (hu.le.trans qt)
  refine mem_biUnion.mpr ⟨slot J q+1,mem_Icc.mpr ⟨Nat.succ_pos _,jt⟩,
    mem_image.mpr ⟨(slot J p+1,z),in_row.mpr ⟨⟨Nat.succ_pos _,ij⟩,⟨hz,dt⟩,?_,?_⟩,rfl⟩⟩
  · exact fun r hr h => hu.trans_le (rough r hr h)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hi.le hu.le)).trans size

lemma serve (hj : 0 < J) (ha : 0 < a) (ht : a ≤ T) :
    ∃ d ∈ candidates J T, 0 < d ∧ a ∣ d ∧ d ≤ overhead J * T := by
  have hq : 0 < common J := pow_pos (Nat.lcmUpto_pos _) _
  have hs : 0 < (4:ℕ)^(2*J) := by positivity
  have overhead_pos : 0 < overhead J := Nat.mul_pos hq (pow_pos hs _)
  obtain ⟨u,v,hu,hv,smooth,rough,he⟩ := smooth_rough (2*J) ha
  have vt : v ≤ T := (Nat.le_mul_of_pos_left v hu).trans (he.le.trans ht)
  by_cases hbad : ¬ u ∣ common J
  · obtain ⟨p,hp,hp',hd⟩ := bad_dvd hu smooth hbad
    have hd' : badPower (2*J) p ∣ a := he ▸ dvd_mul_of_dvd_left hd v
    have hm := exceptional hp hp' hd' ha ht
    exact ⟨a,mem_insert_of_mem (mem_union_left _ (mem_union_left _ hm)),ha,dvd_rfl,
      ht.trans (Nat.le_mul_of_pos_left T overhead_pos)⟩
  have hd := not_not.mp hbad
  rw [←he]
  by_cases h1 : v = 1
  · rw [h1,mul_one]
    exact ⟨common J,mem_insert_self _ _,hq,hd,
      (Nat.le_mul_of_pos_right _ (pow_pos hs 2)).trans
        (Nat.le_mul_of_pos_right _ (ha.trans_le ht))⟩
  by_cases h2 : v.Prime
  · obtain ⟨bp,bd,bs⟩ := serve_batch hj h2 vt
    have i : slot J v + 1 ≤ T / J := (Nat.le_div_iff_mul_le hj).mpr
      ((batch_index (rough v h2 dvd_rfl)).le.trans vt)
    have hm : common J * batch J T (slot J v) ∈ singles J T :=
      mem_image.mpr ⟨_,mem_Ioc.mpr ⟨Nat.succ_pos _,i⟩,rfl⟩
    refine ⟨_,mem_insert_of_mem (mem_union_left _ (mem_union_right _ hm)),
      Nat.mul_pos hq bp, mul_dvd_mul hd bd,?_⟩
    rw [overhead,mul_assoc]
    exact Nat.mul_le_mul_left _ (bs.trans (Nat.mul_le_mul
      (by rw [sq]; exact Nat.le_mul_of_pos_right _ hs) vt))
  obtain ⟨p,q,z,hp,hq',hpJ,hpq,hz,hr,hz'⟩ := two_primes hv h1 h2 rough
  rw [←hz']
  have size := hz'.le.trans vt
  have pq : p*q ≤ T := (Nat.le_mul_of_pos_right _ hz).trans size
  obtain ⟨pb,pd,ps⟩ := serve_batch hj hp ((Nat.le_mul_of_pos_right _ hq'.pos).trans pq)
  obtain ⟨qb,qd,qs⟩ := serve_batch hj hq' ((Nat.le_mul_of_pos_left _ hp.pos).trans pq)
  have served := pair_member hj hpJ hpq hz hr size
  refine ⟨_,mem_insert_of_mem (mem_union_right _ served),
    Nat.mul_pos hq (Nat.mul_pos (Nat.mul_pos pb qb) hz),
    mul_dvd_mul hd (mul_dvd_mul (mul_dvd_mul pd qd) dvd_rfl),?_⟩
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right z (Nat.mul_le_mul ps qs))).trans
  rw [overhead,mul_assoc (common J),mul_mul_mul_comm _ p _ q,mul_assoc _ (p*q) z,←sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)

lemma paired_count (hj : 0 < J) (T : ℕ) :
    (J:ℝ)^2 * (paired J T).card ≤ T * (1 + Real.log T) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T) (Nat.cast_nonneg T))
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le)
    (by positivity : 0 ≤ (J:ℝ)^2))
  rw [Nat.cast_sum,mul_sum,harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  apply sum_le_sum
  intro j hj'
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le)
    (by positivity : 0 ≤ (J:ℝ)^2))
  have p : 0 < j := (mem_Icc.mp hj').1
  rw [Rat.cast_inv,Rat.cast_natCast,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have e : ((row T J j).card:ℝ) * J * (j*J) ≤ T := by exact_mod_cast row_bound p hj
  linarith only [e]

lemma count (hj : 0 < J) (T : ℕ) :
    (J:ℝ)^2 * (candidates J T).card ≤ (J:ℝ)^2 + 2*T*J + T*(1+Real.log T) := by
  have c : (candidates J T).card ≤ (exceptions T (2*J)).card + (singles J T).card +
      (paired J T).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)
  have e : (J:ℝ) * (exceptions T (2*J)).card ≤ T := by
    exact_mod_cast (Nat.mul_le_mul_right _ (by omega : J ≤ 2*J)).trans (exceptions_size T (2*J))
  have s : (J:ℝ) * (singles J T).card ≤ T := by
    have b : (singles J T).card ≤ T/J := by
      apply card_image_le.trans
      rw [Nat.card_Ioc,Nat.sub_zero]
    exact_mod_cast (Nat.mul_le_mul_left _ b).trans (Nat.mul_div_le T J)
  have w := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr c) (sq_nonneg (J:ℝ))
  push_cast at w
  linarith only [w,paired_count hj T, mul_le_mul_of_nonneg_left e (Nat.cast_nonneg J),
    mul_le_mul_of_nonneg_left s (Nat.cast_nonneg J)]

lemma overhead_bound (J : ℕ) : (overhead J : ℝ) ≤ Real.exp (56*J) := by
  have p := Nat.lcmUpto_pos (2*J)
  have psi := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) (2*J))
  rw [Chebyshev.psi_eq_log_lcmUpto] at psi
  have l4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have pos : 0 < (overhead J : ℝ) := by unfold overhead common; positivity
  rw [← Real.log_le_log_iff pos (Real.exp_pos _),Real.log_exp]
  unfold overhead common
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast at psi ⊢
  linarith only [psi,mul_le_mul_of_nonneg_right l4 (Nat.cast_nonneg (α:=ℝ) J)]

theorem divisor_cover_nat (hj : 0 < J) (budget : overhead J * T ≤ N) :
    ∃ U : Finset ℕ, (J:ℝ)^2 * U.card ≤ (J:ℝ)^2 + 2*T*J + T*(1+Real.log T) ∧
      (∀ d ∈ U, 0 < d ∧ d ≤ N) ∧
      ∀ a : ℕ, 0 < a → a ≤ T → ∃ d ∈ U, a ∣ d := by
  refine ⟨(candidates J T).filter (fun d => 0 < d ∧ d ≤ N),?_,fun d hd => (mem_filter.mp hd).2,?_⟩
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _))
      (sq_nonneg (J:ℝ))).trans (count hj T)
  intro a ha ht
  obtain ⟨d,hd,dp,da,dn⟩ := serve hj ha ht
  exact ⟨d,mem_filter.mpr ⟨hd,dp,dn.trans budget⟩,da⟩

/-- The finite divisor cover. Taking J comparable with log T yields O(T / log T)
moduli. The only size requirement is that the allowable moduli extend by the
factor exp(56 J) beyond T. -/
theorem divisor_cover (hj : 0 < J) (hcap : Real.exp (56*J) * T ≤ N) :
    ∃ U : Finset ℕ, (J:ℝ)^2 * U.card ≤ (J:ℝ)^2 + 2*T*J + T*(1+Real.log T) ∧
      (∀ d ∈ U, 0 < d ∧ d ≤ N) ∧
      ∀ a : ℕ, 0 < a → a ≤ T → ∃ d ∈ U, a ∣ d := by
  have budget : overhead J * T ≤ N := by
    exact_mod_cast (mul_le_mul_of_nonneg_right (overhead_bound J) (Nat.cast_nonneg T)).trans hcap
  exact divisor_cover_nat hj budget

open Six.CycleFilter Equiv Function

variable {α : Type*} [Fintype α] [DecidableEq α] {m k M : ℕ}

/-- The power filter, the prime marks and both cutoffs together. The cost
condition is stated before the power b is chosen. -/
theorem power_filter (w : Perm α) (fixed : FixedBound w m) (hj : 0 < J)
    (hbudget : 2 * (k*M) ≤ Fintype.card α) (hn : 0 < Fintype.card α)
    (hcap : Fintype.card α < 2^k)
    (hcost : Real.exp (56*J) * T * (2*(m:ℝ)^2) ≤ (Fintype.card α : ℝ)^2) :
    ∃ b : ℕ, 0 < b ∧ b ≤ Fintype.card α ∧ b * Fintype.card α ≤ 2*m^2 ∧
      (∀ p : ℕ, p.Prime → M ≤ (univ.filter fun x => ¬ p ∣ minimalPeriod (w^b) x).card) ∧
      (∀ d : ℕ, 0 < d → d ≤ Fintype.card α / b → (periodClass (w^b) d).card ≤ m) ∧
      (Fintype.card α : ℝ) ≤
        ((univ.filter fun x => T < minimalPeriod (w^b) x ∧
          minimalPeriod (w^b) x ≤ Fintype.card α / b).card : ℝ) +
          k*M + ((J:ℝ)^2 + 2*T*J + T*(1+Real.log T)) / (J:ℝ)^2 * m := by
  obtain ⟨b,hb,bn,marks,E,he,good⟩ := balance (k:=k) (M:=M) w (by omega) hcap
  have cost := fixed.power_cost hb E (by omega) good
  refine ⟨b,hb,bn,cost,marks,fun d hd hd' => fixed.power_class hb hd hd',?_⟩
  have budget : overhead J * T ≤ Fintype.card α / b := by
    have paid : overhead J * T * (2*m^2) ≤ (Fintype.card α)^2 := by
      exact_mod_cast (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (overhead_bound J) (Nat.cast_nonneg T))
        (by positivity : (0:ℝ) ≤ 2*(m:ℝ)^2)).trans hcost
    rw [Nat.le_div_iff_mul_le hb]
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [mul_assoc,←sq]
    exact (Nat.mul_le_mul_left _ cost).trans paid
  obtain ⟨U,price,hu,cover⟩ := divisor_cover_nat hj budget
  have bound := fixed.cover hb E good T U hu cover
  have s : (U.card:ℝ) ≤ ((J:ℝ)^2 + 2*T*J + T*(1+Real.log T)) / (J:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact price
  apply (Nat.cast_le (α:=ℝ) |>.mpr bound).trans
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  exact add_le_add (add_le_add le_rfl (by exact_mod_cast he))
    (mul_le_mul_of_nonneg_right s (Nat.cast_nonneg _))

end Six.CycleDivisorCover
