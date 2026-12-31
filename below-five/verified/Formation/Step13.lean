import Formation.Step12
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.End
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Nat

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/CycleFilter.lean -/
/-!
The period filter and its cost for the interval of powers in paper.tex, lines 58–76.
The iteration follows Improved/FilterPeriods and the common-letter count follows
Sharper/EdgeWitness. Here the threshold and number of iterations are integers,
and all the estimates on fixed letters use only the original first n powers.
-/

noncomputable section
open Finset Equiv Function
namespace Six.CycleFilter

variable {α : Type*} [Fintype α]

private theorem periodic (u : Perm α) (x : α) : x ∈ periodicPts u := by
  rw [injective_iff_periodicPts_eq_univ.mp u.injective]
  trivial

theorem period_pos (u : Perm α) (x : α) : 0 < minimalPeriod u x :=
  minimalPeriod_pos_of_mem_periodicPts (periodic u x)

omit [Fintype α] in
theorem period_power (u : Perm α) (x : α) {a : ℕ} (ha : 0 < a) :
    minimalPeriod (u ^ a) x = minimalPeriod u x / (minimalPeriod u x).gcd a := by
  rw [Perm.coe_pow, minimalPeriod_iterate_eq_div_gcd ha.ne']

/-- Peel off a prime at each step where it divides all but fewer than M periods.
The exceptional set accumulates at most M letters per step. -/
theorem balance (u : Perm α) {k M : ℕ} (hbudget : k * M < Fintype.card α)
    (hcap : Fintype.card α < 2^k) :
    ∃ b : ℕ, 0 < b ∧ b ≤ Fintype.card α ∧
      (∀ p : ℕ, p.Prime → M ≤ (univ.filter fun x => ¬ p ∣ minimalPeriod (u^b) x).card) ∧
      ∃ E : Finset α, E.card ≤ k*M ∧ ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x := by
  classical
  let P (b : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → M ≤ (univ.filter fun x => ¬ p ∣ minimalPeriod (u^b) x).card
  let rec stop {i b : ℕ} (hi : i ≤ k) (hb : 2^i ≤ b) (E : Finset α)
      (he : E.card ≤ i*M)
      (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x) :
      ∃ a : ℕ, 0 < a ∧ a ≤ Fintype.card α ∧ P a ∧
        ∃ F : Finset α, F.card ≤ k*M ∧
          ∀ x ∉ F, a * minimalPeriod (u^a) x = minimalPeriod u x := by
    have few := he.trans (Nat.mul_le_mul_right M hi)
    obtain ⟨x,hx⟩ : ∃ x, x ∉ E := by
      by_contra! h
      exact (few.trans_lt hbudget).not_ge
        (by rw [← card_univ]; exact card_le_card (fun x _ => h x))
    have top : b ≤ Fintype.card α := (Nat.le_mul_of_pos_right _ (period_pos _ x)).trans
      ((good x hx).le.trans minimalPeriod_le_card)
    have bp : 0 < b := (Nat.pow_pos (by decide : 0 < 2)).trans_le hb
    by_cases done : P b
    · exact ⟨b,bp,top,done,E,few,good⟩
    unfold P at done
    push Not at done
    obtain ⟨p,hp,hm⟩ := done
    have more : i < k := lt_of_not_ge (fun hi' => hcap.not_ge
      ((Nat.pow_le_pow_right (by decide) hi').trans (hb.trans top)))
    let Y := univ.filter fun x => ¬ p ∣ minimalPeriod (u^b) x
    refine stop more (b := b*p) (by rw [pow_succ]; exact Nat.mul_le_mul hb hp.two_le)
      (E ∪ Y) ?_ ?_
    · rw [Nat.succ_mul]
      exact (card_union_le E Y).trans (Nat.add_le_add he hm.le)
    intro y hy
    have hy' := not_or.mp (mt mem_union.mpr hy)
    have f : p ∣ minimalPeriod (u^b) y := by
      by_contra c
      exact hy'.2 (mem_filter.mpr ⟨mem_univ _,c⟩)
    rw [pow_mul,period_power _ _ hp.pos,Nat.gcd_eq_right f,mul_assoc,
      Nat.mul_div_cancel' f,good y hy'.1]
  termination_by k-i
  decreasing_by omega
  exact stop (i := 0) (b := 1) (Nat.zero_le _) (by simp) ∅ (by simp) (by simp)

variable [DecidableEq α]

def fixedLetters (u : Perm α) : Finset α := univ.filter fun x => u x = x

def periodClass (u : Perm α) (d : ℕ) : Finset α :=
  univ.filter fun x => minimalPeriod u x = d

/-- The bound on fixed points is required only for exponents between 1 and n. -/
def FixedBound (u : Perm α) (m : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ Fintype.card α → (fixedLetters (u^a)).card ≤ m

theorem mem_fixed {u : Perm α} {x : α} {a : ℕ} :
    x ∈ fixedLetters (u^a) ↔ minimalPeriod u x ∣ a := by
  simp only [fixedLetters, mem_filter, mem_univ, true_and, Perm.coe_pow]
  exact isPeriodicPt_iff_minimalPeriod_dvd

theorem period_le_class (u : Perm α) (x : α) :
    minimalPeriod u x ≤ (periodClass u (minimalPeriod u x)).card := by
  let f (a : ℕ) := (u^a) x
  have inj : Set.InjOn f ↑(range (minimalPeriod u x)) := by
    intro a ha b hb hab
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp ha)
      (mem_range.mp hb)).mp hab
  suffices ((range (minimalPeriod u x)).image f).card ≤ (periodClass u (minimalPeriod u x)).card by
    rwa [card_image_of_injOn inj, card_range] at this
  apply card_le_card
  intro y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_univ _,minimalPeriod_apply_iterate (periodic u x) a⟩

variable {u : Perm α} {b d m : ℕ}

theorem FixedBound.class_le (h : FixedBound u m) (d : ℕ) :
    (periodClass u d).card ≤ m := by
  by_cases hd : (periodClass u d).Nonempty
  · obtain ⟨x,hx⟩ := hd
    have e : minimalPeriod u x = d := (mem_filter.mp hx).2
    refine (card_le_card ?_).trans (h d ((period_pos u x).trans_eq e)
      (e.symm.le.trans minimalPeriod_le_card))
    intro y hy
    exact mem_fixed.mpr (dvd_of_eq (mem_filter.mp hy).2)
  rw [not_nonempty_iff_eq_empty.mp hd, card_empty]
  exact Nat.zero_le _

theorem FixedBound.period_le (h : FixedBound u m) (x : α) : minimalPeriod u x ≤ m :=
  (period_le_class _ _).trans (h.class_le _)

theorem FixedBound.square (h : FixedBound u m) : Fintype.card α ≤ m^2 := by
  have hc : (univ : Finset α).card ≤ m * (Icc 1 m).card := by
    refine card_le_mul_card_image_of_maps_to (f := minimalPeriod u)
      (fun x _ => mem_Icc.mpr ⟨period_pos _ _, h.period_le x⟩) m (fun d _ => h.class_le d)
  simpa [sq] using hc

/-- The common letters have original periods in the set of multiples of b up to m.
Counting them by their shortened period gives the loss in the exponent budget. -/
theorem FixedBound.common_count (h : FixedBound u m) (hb : 0 < b)
    (E : Finset α) (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x) :
    b * (Fintype.card α - E.card) ≤ m^2 := by
  have shorter (x : α) (hx : x ∉ E) : minimalPeriod (u^b) x ≤ m / b := by
    rw [Nat.le_div_iff_mul_le hb, mul_comm, good x hx]
    exact h.period_le x
  have num : (univ \ E).card ≤ m * (Icc 1 (m/b)).card := by
    refine card_le_mul_card_image_of_maps_to (f := minimalPeriod (u^b))
      (fun x hx => mem_Icc.mpr ⟨period_pos _ _,shorter x (mem_sdiff.mp hx).2⟩) m ?_
    intro d _
    refine (card_le_card ?_).trans (h.class_le (b*d))
    intro x hx
    obtain ⟨inside,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [←good x (mem_sdiff.mp inside).2,eq]⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel, card_sdiff_of_subset (subset_univ E), card_univ] at num
  calc
    _ ≤ b * (m * (m/b)) := Nat.mul_le_mul_left _ num
    _ = m * (m/b*b) := by ac_rfl
    _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self m b)

theorem FixedBound.power_cost (h : FixedBound u m) (hb : 0 < b)
    (E : Finset α) (he : 2 * E.card ≤ Fintype.card α)
    (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x) :
    b * Fintype.card α ≤ 2 * m^2 := by
  calc
    _ ≤ b * (2 * (Fintype.card α - E.card)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (b * (Fintype.card α - E.card)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (h.common_count hb E good)

theorem FixedBound.power_fixed (h : FixedBound u m) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ≤ Fintype.card α / b) :
    (fixedLetters ((u^b)^d)).card ≤ m := by
  rw [←pow_mul]
  exact h (b*d) (Nat.mul_pos hb hd) (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hb).mp hd')

theorem FixedBound.power_class (h : FixedBound u m) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ≤ Fintype.card α / b) :
    (periodClass (u^b) d).card ≤ m := by
  refine (card_le_card ?_).trans (h.power_fixed hb hd hd')
  intro x hx
  exact mem_fixed.mpr (dvd_of_eq (mem_filter.mp hx).2)

/-- Given a divisor cover of the first T integers by moduli up to n/b,
each modulus costs at most m letters. The high cutoff costs at most E.card. -/
theorem FixedBound.cover (h : FixedBound u m) (hb : 0 < b)
    (E : Finset α) (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x)
    (T : ℕ) (U : Finset ℕ)
    (hu : ∀ d ∈ U, 0 < d ∧ d ≤ Fintype.card α / b)
    (hc : ∀ a : ℕ, 0 < a → a ≤ T → ∃ d ∈ U, a ∣ d) :
    Fintype.card α ≤
      (univ.filter fun x => T < minimalPeriod (u^b) x ∧
        minimalPeriod (u^b) x ≤ Fintype.card α / b).card + E.card + U.card * m := by
  let G := univ.filter fun x => T < minimalPeriod (u^b) x ∧
    minimalPeriod (u^b) x ≤ Fintype.card α / b
  let Y (d : ℕ) := fixedLetters ((u^b)^d)
  have cover : univ ⊆ (G ∪ E) ∪ U.biUnion Y := by
    intro x _
    by_cases hx : x ∈ E
    · exact mem_union_left _ (mem_union_right _ hx)
    by_cases hs : T < minimalPeriod (u^b) x
    · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hs,?_⟩))
      rw [Nat.le_div_iff_mul_le hb, mul_comm, good x hx]
      exact minimalPeriod_le_card
    obtain ⟨d,hd,dvd⟩ := hc _ (period_pos _ _) (Nat.le_of_not_lt hs)
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_fixed.mpr dvd⟩)
  rw [← card_univ]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le G E) (card_biUnion_le_card_mul U Y m fun d hd =>
      h.power_fixed hb (hu d hd).1 (hu d hd).2)))

end Six.CycleFilter
end
end

section
/- Six/CycleDivisorCover.lean -/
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
end
end

section
/- Six/CycleRoots.lean -/
/-!
The lifting argument in paper.tex, lines 180–182 and 3244.
Only the marks for the exponent being lifted enter the proof.
-/

open Finset Equiv

namespace Six.CycleRoots

variable {α : Type*} [Fintype α]

noncomputable def mark (v : Perm α) (p : ℕ) : Finset α :=
  univ.filter fun x => Nat.Coprime (Function.minimalPeriod v x) p

omit [Fintype α] in
private lemma pow_congr {v : Perm α} {x : α} {a b : ℕ}
    (h : a ≡ b [MOD Function.minimalPeriod v x]) : (v ^ a) x = (v ^ b) x := by
  rw [Perm.coe_pow, Perm.coe_pow, ← Function.iterate_mod_minimalPeriod_eq (n := a),
    ← Function.iterate_mod_minimalPeriod_eq (n := b),
    show a % Function.minimalPeriod v x = b % Function.minimalPeriod v x from h]

/-- A common power recovers the images of any point marked for both roots.
The Chinese remainder argument of Improved.FilterPeriods also works for composite exponents. -/
theorem common_root {v u : Perm α} {p : ℕ} {x : α} (hpow : v ^ p = u ^ p)
    (hv : x ∈ mark v p) (hu : x ∈ mark u p) : v x = u x := by
  have hc := (mem_filter.mp hv).2.symm.mul_right (mem_filter.mp hu).2.symm
  obtain ⟨b, hb, he⟩ := Nat.chineseRemainder hc 0 1
  obtain ⟨a, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hb
  have h := congrArg (fun z : Perm α => (z ^ a) x) hpow
  change ((v ^ p) ^ a) x = ((u ^ p) ^ a) x at h
  rwa [← pow_mul, ← pow_mul, pow_congr (v := v) (he.of_dvd (dvd_mul_right _ _)),
    pow_congr (v := u) (he.of_dvd (dvd_mul_left _ _)), pow_one, pow_one] at h

variable [DecidableEq α]

/-- The incidence bound with an integral gap of at least one.
This form accommodates both fixed-letter thresholds in the paper. -/
theorem pack_marks {β : Type*} (S : Finset β) (A : β → Finset α) (M D : ℕ)
    (hgap : Fintype.card α * D < M ^ 2)
    (hmark : ∀ v ∈ S, M ≤ (A v).card)
    (hpair : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → (A v ∩ A u).card ≤ D) :
    S.card ≤ (Fintype.card α) ^ 2 := by
  classical
  let n := Fintype.card α
  let f (v : β) (x : α) : ℕ := if x ∈ A v then 1 else 0
  let m (x : α) : ℕ := ∑ v ∈ S, f v x
  have hmass : S.card * M ≤ ∑ x, m x := by
    simp only [m]
    rw [sum_comm]
    calc
      _ = ∑ _v ∈ S, M := by simp
      _ ≤ _ := sum_le_sum fun v hv =>
        (hmark v hv).trans_eq (card_eq_sum_ite (subset_univ (A v)))
  have hcross (v u : β) : ∑ x, f v x * f u x = (A v ∩ A u).card := by
    rw [card_eq_sum_ite (subset_univ _)]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ A v <;> simp [f, h]
  have hsq : ∑ x, m x ^ 2 ≤ S.card * (n + S.card * D) := by
    calc
      _ = ∑ v ∈ S, ∑ u ∈ S, (A v ∩ A u).card := by
        simp only [m, pow_two, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl (fun u _ => hcross v u)
      _ ≤ ∑ _v ∈ S, (n + S.card * D) := by
        refine sum_le_sum fun v hv => ?_
        calc
          _ ≤ ∑ u ∈ S, ((if v = u then n else 0) + D) := by
            refine sum_le_sum fun u hu => ?_
            by_cases h : v = u
            · rw [ite_eq_left h]
              exact (card_le_univ _).trans (Nat.le_add_right _ _)
            · rw [ite_eq_right h, zero_add]
              exact hpair v hv u hu h
          _ = _ := by simp [sum_add_distrib, hv]
      _ = _ := by simp
  have cs : (∑ x, m x) ^ 2 ≤ n * ∑ x, m x ^ 2 := by
    simpa [n] using sum_mul_sq_le_sq_mul_sq univ (fun _ : α => (1 : ℕ)) m
  have hle : (S.card * M) ^ 2 ≤ n * (S.card * (n + S.card * D)) :=
    (Nat.pow_le_pow_left hmass 2).trans (cs.trans (Nat.mul_le_mul_left n hsq))
  by_cases hpos : 0 < S.card
  · apply Nat.le_of_mul_le_mul_left _ hpos
    apply Nat.le_of_add_le_add_left (a := S.card ^ 2 * (n * D))
    calc
      _ = S.card ^ 2 * (n * D + 1) := by ring
      _ ≤ S.card ^ 2 * M ^ 2 := Nat.mul_le_mul_left _ hgap
      _ = (S.card * M) ^ 2 := (mul_pow ..).symm
      _ ≤ _ := hle
      _ = S.card ^ 2 * (n * D) + S.card * (Fintype.card α) ^ 2 := by dsimp [n]; ring
  · exact (Nat.eq_zero_of_not_pos hpos).le.trans (Nat.zero_le _)

theorem few_roots (S : Finset (Perm α)) (w : Perm α) (p M D : ℕ)
    (hgap : Fintype.card α * D < M ^ 2)
    (hpow : ∀ v ∈ S, v ^ p = w)
    (hmark : ∀ v ∈ S, M ≤ (mark v p).card)
    (hsep : ∀ v ∈ S, ∀ u ∈ S, v ≠ u → (univ.filter (fun x => v x = u x)).card ≤ D) :
    S.card ≤ (Fintype.card α) ^ 2 := by
  refine pack_marks S (fun v => mark v p) M D hgap hmark ?_
  intro v hv u hu hne
  refine (card_le_card ?_).trans (hsep v hv u hu hne)
  intro x hx
  obtain ⟨hxv, hxu⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨mem_univ _, common_root ((hpow v hv).trans (hpow u hu).symm) hxv hxu⟩

end Six.CycleRoots
end

section
/- Six/CycleInterval.lean -/
/-!
Paper.tex, lines 58–91. Explicit parameters in the period filter.
At the original fixed-letter threshold the number of lost letters is bounded by
21,000,000 n / (log n)^(1/3). The size assumption is weaker than the one
in Improved.Scale.Room. No estimate beyond the first n powers is used.
-/

noncomputable section
open Finset Equiv Real Function
open Six.CycleFilter Six.CycleDivisorCover
namespace Six.CycleInterval

def window (n m : ℕ) := ⌈(Real.log n)^(2/3:ℝ) * n / m⌉₊
def steps (n : ℕ) := ⌈6 * Real.log n⌉₊
def threshold (n : ℕ) := ⌈2 * (n:ℝ)^(95/100:ℝ)⌉₊
def width (n : ℕ) := ⌊Real.log n / 700⌋₊

variable {n m : ℕ}

lemma spend (hn : 1 ≤ (n:ℝ)) (hl : 10^20 ≤ Real.log n)
    {x y : ℝ} (hxy : x + 1/1000 ≤ y) :
    42 * (Real.log n)^2 * (n:ℝ)^x ≤ (n:ℝ)^y := by
  have np : (0:ℝ) < n := zero_lt_one.trans_le hn
  have lp : 0 < Real.log n := by linarith only [hl]
  have hroot : (10:ℝ)^10 ≤ √(Real.log n) := Real.le_sqrt_of_sq_le (by linarith only [hl])
  have smooth := Real.log_le_rpow_div lp.le (by norm_num : (0:ℝ) < 1/2)
  rw [←Real.sqrt_eq_rpow] at smooth
  have weight := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (Real.log n))
  rw [←sq,Real.sq_sqrt lp.le] at weight
  have spare : 42 * (Real.log n)^2 ≤ (n:ℝ)^(1/1000:ℝ) := by
    rw [←Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow np]
    push_cast
    linarith only [hl,weight,smooth,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 42)]
  apply (mul_le_mul_of_nonneg_right spare (Real.rpow_pos_of_pos np x).le).trans
  rw [←Real.rpow_add np,add_comm]
  exact Real.rpow_le_rpow_of_exponent_le hn hxy

theorem step_cap (hn : 1 ≤ (n:ℝ)) (hl : 10^20 ≤ Real.log n) : n < 2^steps n := by
  have np : (0:ℝ) < n := zero_lt_one.trans_le hn
  have l2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  suffices (n:ℝ) < 2^steps n by exact_mod_cast this
  rw [←Real.log_lt_log_iff np (by positivity), Real.log_pow]
  have c : 6 * Real.log n ≤ steps n := Nat.le_ceil _
  linarith only [hl,c,mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) (steps n))]

lemma mark_cost (hn : 1 ≤ (n:ℝ)) (hl : 10^20 ≤ Real.log n) :
    2 * (steps n * threshold n) ≤ n ∧
      (Real.log n)^(1/3:ℝ) * ((steps n:ℝ) * threshold n) ≤ (n:ℝ) := by
  have lp : 1 ≤ Real.log n := by linarith only [hl]
  have lp' := zero_lt_one.trans_le lp
  have one : 1 ≤ (n:ℝ)^(95/100:ℝ) := Real.one_le_rpow hn (by norm_num)
  have k : (steps n:ℝ) ≤ 7 * Real.log n := by
    unfold steps
    linarith only [lp,Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * Real.log n)]
  have m : (threshold n:ℝ) ≤ 3 * (n:ℝ)^(95/100:ℝ) := by
    unfold threshold
    linarith only [one,Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (n:ℝ)^(95/100:ℝ))]
  have b : (Real.log n)^(1/3:ℝ) ≤ Real.log n :=
    (Real.rpow_le_rpow_of_exponent_le lp (by norm_num : (1:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _)
  have paid : 2 * Real.log n * ((steps n:ℝ) * threshold n) ≤ n := by
    have s := spend hn hl (by norm_num : (95:ℝ)/100 + 1/1000 ≤ 1)
    rw [Real.rpow_one] at s
    apply (mul_le_mul_of_nonneg_left (mul_le_mul k m (Nat.cast_nonneg _) (by positivity))
      (by positivity : 0 ≤ 2 * Real.log n)).trans
    linarith only [s]
  constructor
  · have c : (2:ℝ) * ((steps n:ℝ) * threshold n) ≤ n :=
      (mul_le_mul_of_nonneg_right (by linarith only [lp] : 2 ≤ 2 * Real.log n)
        (by positivity)).trans paid
    exact_mod_cast c
  exact (mul_le_mul_of_nonneg_right (by linarith only [b,lp] :
    (Real.log n)^(1/3:ℝ) ≤ 2 * Real.log n) (by positivity)).trans paid

private lemma width_bounds (hl : 10^20 ≤ Real.log n) :
    0 < width n ∧ Real.log n ≤ 1400 * width n ∧ (width n:ℝ) ≤ Real.log n / 700 := by
  have lp : 0 < Real.log n := by linarith only [hl]
  have up : (width n:ℝ) ≤ Real.log n / 700 := Nat.floor_le (by positivity)
  have low : Real.log n / 700 < (width n:ℝ) + 1 := Nat.lt_floor_add_one _
  have pos : 0 < (width n:ℝ) := by linarith only [hl,low]
  exact ⟨Nat.cast_pos.mp pos,by linarith only [hl,low],up⟩

private lemma window_cost (hn : 1 ≤ (n:ℝ)) (hl : 10^20 ≤ Real.log n)
    (hm : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) (mp : 0 < (m:ℝ)) :
    ((window n m:ℝ) * m ≤ 2 * (Real.log n)^(2/3:ℝ) * n) ∧
    4 * (Real.log n)^(2/3:ℝ) * m ≤ (n:ℝ)^(805/1000:ℝ) ∧
    Real.log n * m ≤ (n:ℝ) ∧ Real.log (window n m) ≤ 2 * Real.log n := by
  have np := zero_lt_one.trans_le hn
  have lp : 1 ≤ Real.log n := by linarith only [hl]
  have lp' := zero_lt_one.trans_le lp
  have ap : 1 ≤ (Real.log n)^(2/3:ℝ) := Real.one_le_rpow lp (by norm_num)
  have al : (Real.log n)^(2/3:ℝ) ≤ Real.log n :=
    (Real.rpow_le_rpow_of_exponent_le lp (by norm_num : (2:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _)
  have sqlo : Real.log n ≤ Real.log n ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right lp'.le lp
  have spend' := spend hn hl (by norm_num : (804:ℝ)/1000 + 1/1000 ≤ 805/1000)
  have small : (n:ℝ)^(805/1000:ℝ) ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (805:ℝ)/1000 ≤ 1)).trans_eq (Real.rpow_one _)
  have paid : 4 * (Real.log n)^(2/3:ℝ) * m ≤ (n:ℝ)^(805/1000:ℝ) :=
    (mul_le_mul (by linarith only [lp,al,sqlo] : 4 * (Real.log n)^(2/3:ℝ) ≤ 42*(Real.log n)^2)
      hm mp.le (by positivity)).trans spend'
  have lm : Real.log n * m ≤ (n:ℝ) :=
    (mul_le_mul (by linarith only [lp,sqlo] : Real.log n ≤ 42*(Real.log n)^2)
      hm mp.le (by positivity)).trans (spend'.trans small)
  have mn : (m:ℝ) ≤ n := (le_mul_of_one_le_left mp.le lp).trans lm
  have t : (window n m:ℝ) * m ≤ 2 * (Real.log n)^(2/3:ℝ) * n := by
    have c : (window n m:ℝ) ≤ (Real.log n)^(2/3:ℝ) * n / m + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have cm := mul_le_mul_of_nonneg_right c mp.le
    rw [add_mul,div_mul_cancel₀ _ mp.ne',one_mul] at cm
    linarith only [cm,mn,mul_le_mul_of_nonneg_right ap np.le]
  refine ⟨t,paid,lm,?_⟩
  have up := spend hn hl (by norm_num : (0:ℝ) + 1/1000 ≤ 1)
  rw [Real.rpow_zero,Real.rpow_one,mul_one] at up
  have tp : 0 < (window n m:ℝ) :=
    (by positivity : 0 < (Real.log n)^(2/3:ℝ) * n / m).trans_le (Nat.le_ceil _)
  have one : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp mp)
  have lim : (window n m:ℝ) ≤ (n:ℝ)^2 := by
    apply ((le_mul_of_one_le_right tp.le one).trans t).trans
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [lp,al,sqlo,up]) np.le
  have log := Real.log_le_log tp lim
  rw [Real.log_pow] at log
  norm_num at log
  exact log

private lemma loss {L A B N M K T W G R : ℝ} (lp : 1 ≤ L) (np : 0 < N)
    (jp : 0 < W) (mp : 0 < M) (tp : 0 ≤ T)
    (ab : A * B = L) (ap : 1 ≤ A)
    (wj : L ≤ 1400 * W) (jw : W ≤ L / 700)
    (tm : T * M ≤ 2 * A * N) (lm : L * M ≤ N)
    (ht : R ≤ 2 * L) (hk : B * K ≤ N)
    (hg : N ≤ G + K + (W^2 + 2*T*W + T*(1+R))/W^2 * M) :
    B * (N - G) ≤ 21000000 * N := by
  have pp := zero_lt_one.trans_le lp
  have aa := zero_lt_one.trans_le ap
  have bp : 0 < B := pos_of_mul_pos_right (ab.symm ▸ pp : 0 < A * B) aa.le
  have bl : B ≤ L := (le_mul_of_one_le_left bp.le ap).trans_eq ab
  have price : L * (2*T*W + T*(1+R)) ≤ 10000000 * T * W^2 := by
    have w : L^2 ≤ (1400*W)^2 := pow_le_pow_left₀ pp.le wj 2
    have e : 2*T*W + T*(1+R) ≤ 5*T*L := by
      linarith only [mul_le_mul_of_nonneg_left (by linarith only [lp,jw,ht] :
        2*W + (1+R) ≤ 5*L) tp]
    linarith only [mul_le_mul_of_nonneg_left e pp.le, mul_le_mul_of_nonneg_left w tp,
      mul_nonneg tp (sq_nonneg W)]
  have mass : B * ((W^2 + 2*T*W + T*(1+R))/W^2 * M) ≤ 20000001 * N := by
    have paid : (2*T*W + T*(1+R)) * B * M ≤ 20000000 * N * W^2 := by
      apply le_of_mul_le_mul_left _ aa
      have extra := mul_le_mul_of_nonneg_right price mp.le
      rw [←ab] at extra
      linarith only [extra,mul_le_mul_of_nonneg_right tm (sq_nonneg W)]
    have small := (mul_le_mul_of_nonneg_right bl mp.le).trans lm
    rw [div_mul_eq_mul_div,mul_div_assoc',div_le_iff₀ (by positivity)]
    linarith only [paid,mul_le_mul_of_nonneg_right small (sq_nonneg W)]
  linarith only [np,hk,mass,mul_le_mul_of_nonneg_left hg bp.le]

/-- A single choice of the filtering power, using the paper's thresholds.
The conclusion states a finite bound on the exceptional proportion, decaying
as the inverse cube root of log n. -/
theorem interval {α : Type*} [Fintype α] [DecidableEq α] (u : Perm α)
    (hcard : Fintype.card α = n) (hn : 1 ≤ n) (hl : 10^20 ≤ Real.log n)
    (hfix : FixedBound u m) (hm : (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    ∃ b : ℕ, 0 < b ∧ b ≤ n ∧ b * n ≤ 2*m^2 ∧
      (b:ℝ) * window n m ≤ (n:ℝ)^(805/1000:ℝ) ∧
      (∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark (u^b) p).card) ∧
      (∀ d : ℕ, 0 < d → d ≤ n / b → (periodClass (u^b) d).card ≤ m) ∧
      (Real.log n)^(1/3:ℝ) * ((n:ℝ) -
        ((univ.filter fun x => window n m < minimalPeriod (u^b) x ∧
          minimalPeriod (u^b) x ≤ n / b).card : ℝ)) ≤ 21000000 * n := by
  have ho : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le ho
  have lp : 1 ≤ Real.log n := by linarith only [hl]
  have ap : 1 ≤ (Real.log n)^(2/3:ℝ) := Real.one_le_rpow lp (by norm_num)
  have mp : 0 < (m:ℝ) := by
    have c := hfix.square
    have nz : m ≠ 0 := by intro e; rw [e] at c; norm_num at c; omega
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz)
  obtain ⟨j,low,up⟩ := width_bounds hl
  obtain ⟨tm,paid,lm,log⟩ := window_cost ho hl hm mp
  obtain ⟨budget,marks⟩ := mark_cost ho hl
  have v : (window n m:ℝ) * (2*(m:ℝ)^2) ≤ (n:ℝ)^(805/1000:ℝ) * n := by
    linarith only [mul_le_mul_of_nonneg_right tm mp.le,mul_le_mul_of_nonneg_right paid np.le]
  have e : Real.exp (56 * width n) ≤ (n:ℝ)^(8/100:ℝ) := by
    rw [←Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,Real.log_rpow np]
    linarith only [up]
  have cap : Real.exp (56 * width n) * window n m * (2*(m:ℝ)^2) ≤ (n:ℝ)^2 := by
    rw [mul_assoc]
    apply (mul_le_mul e v (by positivity) (by positivity)).trans
    rw [←mul_assoc,←Real.rpow_add np,←Real.rpow_add_one np.ne',←Real.rpow_natCast (n:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le ho (by norm_num)
  have bound := power_filter u hfix j (k:=steps n) (M:=threshold n) (T:=window n m)
    (by rw [hcard]; exact budget) (by rw [hcard]; exact hn)
    (by rw [hcard]; exact step_cap ho hl) (by rw [hcard]; exact cap)
  rw [hcard] at bound
  obtain ⟨b,hb,bn,cost,mark,cls,good⟩ := bound
  refine ⟨b,hb,bn,cost,?_,?_,cls,?_⟩
  · have cost' : (b:ℝ)*n ≤ 2*(m:ℝ)^2 := by exact_mod_cast cost
    apply le_of_mul_le_mul_right _ np
    linarith only [v,mul_le_mul_of_nonneg_left cost' (Nat.cast_nonneg (α:=ℝ) (window n m))]
  · intro p hp
    apply (mark p hp).trans
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(hp.coprime_iff_not_dvd.mpr (mem_filter.mp hx).2).symm⟩
  apply loss lp np (Nat.cast_pos.mpr j) mp (Nat.cast_nonneg (window n m)) _ ap low up tm lm
    log marks good
  rw [←Real.rpow_add (zero_lt_one.trans_le lp),show (2:ℝ)/3 + 1/3 = 1 by norm_num,Real.rpow_one]

/-- At the paper's large-size threshold, choose a power attaining the fixed
letter maximum as well as a filtering power. The resulting 90 per cent bound
is the one used by the finite reading lemma. -/
theorem interval90 {α : Type*} [Fintype α] [DecidableEq α] (u : Perm α)
    (hcard : Fintype.card α = n) (hn : 1 ≤ n) (hl : 10^60 ≤ Real.log n)
    (hfix : ∀ j : ℕ, 0 < j → j ≤ n →
      ((fixedLetters (u^j)).card : ℝ) ≤ (n:ℝ)^(804/1000:ℝ)) :
    ∃ j m b : ℕ, 0 < j ∧ j ≤ n ∧ (fixedLetters (u^j)).card = m ∧ FixedBound u m ∧
      n ≤ m^2 ∧ (m:ℝ) ≤ (n:ℝ)^(804/1000:ℝ) ∧
      0 < b ∧ b ≤ n ∧ b * n ≤ 2*m^2 ∧
      (b:ℝ) * window n m ≤ (n:ℝ)^(805/1000:ℝ) ∧
      (∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark (u^b) p).card) ∧
      (∀ d : ℕ, 0 < d → d ≤ n / b → (periodClass (u^b) d).card ≤ m) ∧
      9 * n ≤ 10 * (univ.filter fun x => window n m < minimalPeriod (u^b) x ∧
          minimalPeriod (u^b) x ≤ n / b).card := by
  obtain ⟨j,hj,peak⟩ := exists_max_image (Icc 1 n)
    (fun j : ℕ => (fixedLetters (u^j)).card) (nonempty_Icc.mpr hn)
  obtain ⟨jp,jn⟩ := mem_Icc.mp hj
  let m := (fixedLetters (u^j)).card
  have fixed : FixedBound u m := fun d hd hd' =>
    peak d (mem_Icc.mpr ⟨hd,hd'.trans_eq hcard⟩)
  have top := hfix _ jp jn
  obtain ⟨b,hb,bn,cost,cut,marks,cls,g⟩ := interval u hcard hn (by linarith only [hl]) fixed top
  refine ⟨j,m,b,jp,jn,rfl,fixed,hcard ▸ fixed.square,top,hb,bn,cost,cut,marks,cls,?_⟩
  let G := univ.filter fun x => window n m < minimalPeriod (u^b) x ∧
    minimalPeriod (u^b) x ≤ n / b
  have small : G.card ≤ n := (card_le_univ G).trans_eq hcard
  have lp : 0 ≤ Real.log n := by linarith only [hl]
  have large : 210000000 ≤ (Real.log n)^(1/3:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by norm_num) lp (by norm_num)]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    linarith only [hl]
  have bound := mul_le_mul_of_nonneg_right large
    (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr small))
  change (Real.log n)^(1/3:ℝ) * ((n:ℝ) - G.card) ≤ _ at g
  change 9 * n ≤ 10 * G.card
  exact_mod_cast (show 9 * (n:ℝ) ≤ 10 * G.card by linarith only [bound,g])

end Six.CycleInterval
end
end

section
/- Six/CycleShortFilter.lean -/
/-! Filtering with a reduced upper limit D, for the bounded-power
training argument. All original periods must be at most D.
See paper.tex, lines 58–91 and 3000–3171. -/
noncomputable section
open Finset Equiv Real Function Six.CycleFilter Six.CycleDivisorCover
namespace Six.CycleShortFilter

variable {α : Type*} [Fintype α] [DecidableEq α] {D m k M T J : ℕ}
structure Limit (u : Perm α) (m D : ℕ) : Prop where
  periods : ∀ x, minimalPeriod u x ≤ D
  fix : ∀ a : ℕ, 0 < a → a ≤ D → (fixedLetters (u^a)).card ≤ m

variable {u : Perm α} {b d m : ℕ}

theorem Limit.class_le (h : Limit u m D) (d : ℕ) :
    (periodClass u d).card ≤ m := by
  by_cases hd : (periodClass u d).Nonempty
  · obtain ⟨x,hx⟩ := hd
    have e : minimalPeriod u x = d := (mem_filter.mp hx).2
    refine (card_le_card ?_).trans (h.fix d ((period_pos u x).trans_eq e)
      (e.symm.le.trans (h.periods x)))
    intro y hy
    exact mem_fixed.mpr (dvd_of_eq (mem_filter.mp hy).2)
  rw [not_nonempty_iff_eq_empty.mp hd, card_empty]
  exact Nat.zero_le _

theorem Limit.period_le (h : Limit u m D) (x : α) : minimalPeriod u x ≤ m :=
  (period_le_class _ _).trans (h.class_le _)

theorem Limit.square (h : Limit u m D) : Fintype.card α ≤ m^2 := by
  have hc : (univ : Finset α).card ≤ m * (Icc 1 m).card := by
    refine card_le_mul_card_image_of_maps_to (f := minimalPeriod u)
      (fun x _ => mem_Icc.mpr ⟨period_pos _ _, h.period_le x⟩) m (fun d _ => h.class_le d)
  simpa [sq] using hc

/-- The common letters have original periods in the set of multiples of b up to m.
Counting them by their shortened period gives the loss in the exponent budget. -/
theorem Limit.common_count (h : Limit u m D) (hb : 0 < b)
    (E : Finset α) (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x) :
    b * (Fintype.card α - E.card) ≤ m^2 := by
  have shorter (x : α) (hx : x ∉ E) : minimalPeriod (u^b) x ≤ m / b := by
    rw [Nat.le_div_iff_mul_le hb, mul_comm, good x hx]
    exact h.period_le x
  have num : (univ \ E).card ≤ m * (Icc 1 (m/b)).card := by
    refine card_le_mul_card_image_of_maps_to (f := minimalPeriod (u^b))
      (fun x hx => mem_Icc.mpr ⟨period_pos _ _,shorter x (mem_sdiff.mp hx).2⟩) m ?_
    intro d _
    refine (card_le_card ?_).trans (h.class_le (b*d))
    intro x hx
    obtain ⟨inside,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [←good x (mem_sdiff.mp inside).2,eq]⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel, card_sdiff_of_subset (subset_univ E), card_univ] at num
  calc
    _ ≤ b * (m * (m/b)) := Nat.mul_le_mul_left _ num
    _ = m * (m/b*b) := by ac_rfl
    _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self m b)

theorem Limit.power_cost (h : Limit u m D) (hb : 0 < b)
    (E : Finset α) (he : 2 * E.card ≤ Fintype.card α)
    (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x) :
    b * Fintype.card α ≤ 2 * m^2 := by
  calc
    _ ≤ b * (2 * (Fintype.card α - E.card)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (b * (Fintype.card α - E.card)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (h.common_count hb E good)

theorem Limit.power_fixed (h : Limit u m D) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ≤ D / b) :
    (fixedLetters ((u^b)^d)).card ≤ m := by
  rw [←pow_mul]
  exact h.fix (b*d) (Nat.mul_pos hb hd) (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hb).mp hd')

theorem Limit.power_class (h : Limit u m D) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ≤ D / b) :
    (periodClass (u^b) d).card ≤ m := by
  refine (card_le_card ?_).trans (h.power_fixed hb hd hd')
  intro x hx
  exact mem_fixed.mpr (dvd_of_eq (mem_filter.mp hx).2)

/-- Given a divisor cover of the first T integers by moduli up to n/b,
each modulus costs at most m letters. The high cutoff costs at most E.card. -/
theorem Limit.cover (h : Limit u m D) (hb : 0 < b)
    (E : Finset α) (good : ∀ x ∉ E, b * minimalPeriod (u^b) x = minimalPeriod u x)
    (T : ℕ) (U : Finset ℕ)
    (hu : ∀ d ∈ U, 0 < d ∧ d ≤ D / b)
    (hc : ∀ a : ℕ, 0 < a → a ≤ T → ∃ d ∈ U, a ∣ d) :
    Fintype.card α ≤
      (univ.filter fun x => T < minimalPeriod (u^b) x ∧
        minimalPeriod (u^b) x ≤ D / b).card + E.card + U.card * m := by
  let G := univ.filter fun x => T < minimalPeriod (u^b) x ∧
    minimalPeriod (u^b) x ≤ D / b
  let Y (d : ℕ) := fixedLetters ((u^b)^d)
  have cover : univ ⊆ (G ∪ E) ∪ U.biUnion Y := by
    intro x _
    by_cases hx : x ∈ E
    · exact mem_union_left _ (mem_union_right _ hx)
    by_cases hs : T < minimalPeriod (u^b) x
    · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hs,?_⟩))
      rw [Nat.le_div_iff_mul_le hb, mul_comm, good x hx]
      exact h.periods x
    obtain ⟨d,hd,dvd⟩ := hc _ (period_pos _ _) (Nat.le_of_not_lt hs)
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_fixed.mpr dvd⟩)
  rw [← card_univ]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le G E) (card_biUnion_le_card_mul U Y m fun d hd =>
      h.power_fixed hb (hu d hd).1 (hu d hd).2)))


theorem power_filter (w : Perm α) (fixed : Limit w m D) (hj : 0 < J)
    (hbudget : 2 * (k*M) ≤ Fintype.card α) (hn : 0 < Fintype.card α)
    (hcap : Fintype.card α < 2^k)
    (hcost : Real.exp (56*J) * T * (2*(m:ℝ)^2) ≤ D * (Fintype.card α : ℝ)) :
    ∃ b : ℕ, 0 < b ∧ b ≤ Fintype.card α ∧ b * Fintype.card α ≤ 2*m^2 ∧
      (∀ p : ℕ, p.Prime → M ≤ (univ.filter fun x => ¬ p ∣ minimalPeriod (w^b) x).card) ∧
      (∀ d : ℕ, 0 < d → d ≤ D / b → (periodClass (w^b) d).card ≤ m) ∧
      (Fintype.card α : ℝ) ≤
        ((univ.filter fun x => T < minimalPeriod (w^b) x ∧
          minimalPeriod (w^b) x ≤ D / b).card : ℝ) +
          k*M + ((J:ℝ)^2 + 2*T*J + T*(1+Real.log T)) / (J:ℝ)^2 * m := by
  obtain ⟨b,hb,bn,marks,E,he,good⟩ := balance (k:=k) (M:=M) w (by omega) hcap
  have cost := fixed.power_cost hb E (by omega) good
  refine ⟨b,hb,bn,cost,marks,fun d hd hd' => fixed.power_class hb hd hd',?_⟩
  have budget : overhead J * T ≤ D / b := by
    have paid : overhead J * T * (2*m^2) ≤ D * Fintype.card α := by
      exact_mod_cast (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (overhead_bound J) (Nat.cast_nonneg T))
        (by positivity : (0:ℝ) ≤ 2*(m:ℝ)^2)).trans hcost
    rw [Nat.le_div_iff_mul_le hb]
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [mul_assoc]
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

end Six.CycleShortFilter
end
end

section
/- Six/CycleShortBudget.lean -/
/-! The reduced budget D ≥ n^.55 suffices with width floor(log n / 2550)
when the fixed letters have exponent at most .5265. -/
noncomputable section
open Finset Equiv Real Function Six.CycleFilter Six.CycleShortFilter
open Six.CycleInterval
namespace Six.CycleShortBudget
variable {n m D : ℕ}
def width (n : ℕ) := ⌊Real.log n / 2550⌋₊

private lemma width_bounds (hl : 10^20 ≤ Real.log n) :
    0 < width n ∧ Real.log n ≤ 2600 * width n ∧ (width n:ℝ) ≤ Real.log n / 2550 := by
  have lp : 0 < Real.log n := by linarith only [hl]
  have up : (width n:ℝ) ≤ Real.log n / 2550 := Nat.floor_le (by positivity)
  have low : Real.log n / 2550 < (width n:ℝ) + 1 := Nat.lt_floor_add_one _
  have pos : 0 < (width n:ℝ) := by linarith only [hl,low]
  exact ⟨Nat.cast_pos.mp pos,by linarith only [hl,low],up⟩

private lemma window_cost (hn : 1 ≤ (n:ℝ)) (hl : 10^20 ≤ Real.log n)
    (root : n ≤ m^2) (hm : (m:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ)) (mp : 0 < (m:ℝ)) :
    ((window n m:ℝ) * m ≤ 2 * (Real.log n)^(2/3:ℝ) * n) ∧
    4 * (Real.log n)^(2/3:ℝ) * m ≤ (n:ℝ)^(5275/10000:ℝ) ∧
    Real.log n * m ≤ (n:ℝ) ∧ Real.log (window n m) ≤ Real.log n := by
  have np := zero_lt_one.trans_le hn
  have lp : 1 ≤ Real.log n := by linarith only [hl]
  have lp' := zero_lt_one.trans_le lp
  have ap : 1 ≤ (Real.log n)^(2/3:ℝ) := Real.one_le_rpow lp (by norm_num)
  have al : (Real.log n)^(2/3:ℝ) ≤ Real.log n :=
    (Real.rpow_le_rpow_of_exponent_le lp (by norm_num : (2:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _)
  have sqlo : Real.log n ≤ Real.log n ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right lp'.le lp
  have spend' := spend hn hl (by norm_num : (5265:ℝ)/10000 + 1/1000 ≤ 5275/10000)
  have small : (n:ℝ)^(5275/10000:ℝ) ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (5275:ℝ)/10000 ≤ 1)).trans_eq (Real.rpow_one _)
  have paid : 4 * (Real.log n)^(2/3:ℝ) * m ≤ (n:ℝ)^(5275/10000:ℝ) :=
    (mul_le_mul (by linarith only [lp,al,sqlo] : 4 * (Real.log n)^(2/3:ℝ) ≤ 42*(Real.log n)^2)
      hm mp.le (by positivity)).trans spend'
  have lm : Real.log n * m ≤ (n:ℝ) :=
    (mul_le_mul (by linarith only [lp,sqlo] : Real.log n ≤ 42*(Real.log n)^2)
      hm mp.le (by positivity)).trans (spend'.trans small)
  have mn : (m:ℝ) ≤ n := (le_mul_of_one_le_left mp.le lp).trans lm
  have t : (window n m:ℝ) * m ≤ 2 * (Real.log n)^(2/3:ℝ) * n := by
    have c : (window n m:ℝ) ≤ (Real.log n)^(2/3:ℝ) * n / m + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have cm := mul_le_mul_of_nonneg_right c mp.le
    rw [add_mul,div_mul_cancel₀ _ mp.ne',one_mul] at cm
    linarith only [cm,mn,mul_le_mul_of_nonneg_right ap np.le]
  refine ⟨t,paid,lm,?_⟩
  have up := spend hn hl (by norm_num : (0:ℝ) + 1/1000 ≤ 1)
  rw [Real.rpow_zero,Real.rpow_one,mul_one] at up
  have tp : 0 < (window n m:ℝ) :=
    (by positivity : 0 < (Real.log n)^(2/3:ℝ) * n / m).trans_le (Nat.le_ceil _)
  have one : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp mp)
  have v : (window n m:ℝ) * (2*(m:ℝ)^2) ≤ (n:ℝ)^(5275/10000:ℝ) * n := by
    linarith only [mul_le_mul_of_nonneg_right t mp.le,mul_le_mul_of_nonneg_right paid np.le]
  have mm : (n:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast root
  have lim : (window n m:ℝ) ≤ n := by
    apply le_of_mul_le_mul_right _ np
    linarith only [v,mul_le_mul_of_nonneg_right small np.le,
      mul_le_mul_of_nonneg_left mm tp.le,mul_pos tp np]
  exact Real.log_le_log tp lim

private lemma loss {L A B N M K T W G R : ℝ} (lp : 100 ≤ L) (np : 0 < N)
    (jp : 0 < W) (mp : 0 < M) (tp : 0 ≤ T)
    (ab : A * B = L) (ap : 1 ≤ A)
    (wj : L ≤ 2600 * W) (jw : W ≤ L / 2550)
    (tm : T * M ≤ 2 * A * N) (lm : L * M ≤ N)
    (ht : R ≤ L) (hk : B * K ≤ N)
    (hg : N ≤ G + K + (W^2 + 2*T*W + T*(1+R))/W^2 * M) :
    B * (N - G) ≤ 21000000 * N := by
  have pp : 0 < L := by linarith only [lp]
  have aa := zero_lt_one.trans_le ap
  have bp : 0 < B := pos_of_mul_pos_right (ab.symm ▸ pp : 0 < A * B) aa.le
  have bl : B ≤ L := (le_mul_of_one_le_left bp.le ap).trans_eq ab
  have price : L * (2*T*W + T*(1+R)) ≤ 10000000 * T * W^2 := by
    have w : L^2 ≤ (2600*W)^2 := pow_le_pow_left₀ pp.le wj 2
    have e : 2*T*W + T*(1+R) ≤ 11/10*T*L := by
      linarith only [mul_le_mul_of_nonneg_left (by linarith only [lp,jw,ht] :
        2*W + (1+R) ≤ 11/10*L) tp]
    linarith only [mul_le_mul_of_nonneg_left e pp.le, mul_le_mul_of_nonneg_left w tp,
      mul_nonneg tp (sq_nonneg W)]
  have mass : B * ((W^2 + 2*T*W + T*(1+R))/W^2 * M) ≤ 20000001 * N := by
    have paid : (2*T*W + T*(1+R)) * B * M ≤ 20000000 * N * W^2 := by
      apply le_of_mul_le_mul_left _ aa
      have extra := mul_le_mul_of_nonneg_right price mp.le
      rw [←ab] at extra
      linarith only [extra,mul_le_mul_of_nonneg_right tm (sq_nonneg W)]
    have small := (mul_le_mul_of_nonneg_right bl mp.le).trans lm
    rw [div_mul_eq_mul_div,mul_div_assoc',div_le_iff₀ (by positivity)]
    linarith only [paid,mul_le_mul_of_nonneg_right small (sq_nonneg W)]
  linarith only [np,hk,mass,mul_le_mul_of_nonneg_left hg bp.le]

/-- A single choice of the filtering power, using the paper's thresholds.
The conclusion states a finite bound on the exceptional proportion, decaying
as the inverse cube root of log n. -/
theorem interval {α : Type*} [Fintype α] [DecidableEq α] (u : Perm α)
    (hcard : Fintype.card α = n) (hn : 1 ≤ n) (hl : 10^20 ≤ Real.log n)
    (hfix : Limit u m D) (lo : (n:ℝ)^(55/100:ℝ) ≤ D) (hm : (m:ℝ) ≤ (n:ℝ)^(5265/10000:ℝ)) :
    ∃ b : ℕ, 0 < b ∧ b ≤ n ∧ b * n ≤ 2*m^2 ∧
      (b:ℝ) * window n m ≤ (n:ℝ)^(5275/10000:ℝ) ∧
      (∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark (u^b) p).card) ∧
      (∀ d : ℕ, 0 < d → d ≤ D / b → (periodClass (u^b) d).card ≤ m) ∧
      (Real.log n)^(1/3:ℝ) * ((n:ℝ) -
        ((univ.filter fun x => window n m < minimalPeriod (u^b) x ∧
          minimalPeriod (u^b) x ≤ D / b).card : ℝ)) ≤ 21000000 * n := by
  have ho : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le ho
  have lp : 1 ≤ Real.log n := by linarith only [hl]
  have ap : 1 ≤ (Real.log n)^(2/3:ℝ) := Real.one_le_rpow lp (by norm_num)
  have mp : 0 < (m:ℝ) := by
    have c := hfix.square
    have nz : m ≠ 0 := by intro e; rw [e] at c; norm_num at c; omega
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz)
  obtain ⟨j,low,up⟩ := width_bounds hl
  obtain ⟨tm,paid,lm,log⟩ := window_cost ho hl (by have := hfix.square; omega) hm mp
  obtain ⟨budget,marks⟩ := mark_cost ho hl
  have v : (window n m:ℝ) * (2*(m:ℝ)^2) ≤ (n:ℝ)^(5275/10000:ℝ) * n := by
    linarith only [mul_le_mul_of_nonneg_right tm mp.le,mul_le_mul_of_nonneg_right paid np.le]
  have e : Real.exp (56 * width n) ≤ (n:ℝ)^(22/1000:ℝ) := by
    rw [←Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,Real.log_rpow np]
    linarith only [up]
  have cap : Real.exp (56 * width n) * window n m * (2*(m:ℝ)^2) ≤ (D:ℝ)*n := by
    rw [mul_assoc]
    apply (mul_le_mul e v (by positivity) (by positivity)).trans
    rw [←mul_assoc,←Real.rpow_add np]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le ho (by norm_num)).trans lo) np.le
  have bound := power_filter u hfix j (k:=steps n) (M:=threshold n) (T:=window n m)
    (by rw [hcard]; exact budget) (by rw [hcard]; exact hn)
    (by rw [hcard]; exact step_cap ho hl) (by rw [hcard]; exact cap)
  rw [hcard] at bound
  obtain ⟨b,hb,bn,cost,mark,cls,good⟩ := bound
  refine ⟨b,hb,bn,cost,?_,?_,cls,?_⟩
  · have cost' : (b:ℝ)*n ≤ 2*(m:ℝ)^2 := by exact_mod_cast cost
    apply le_of_mul_le_mul_right _ np
    linarith only [v,mul_le_mul_of_nonneg_left cost' (Nat.cast_nonneg (α:=ℝ) (window n m))]
  · intro p hp
    apply (mark p hp).trans
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(hp.coprime_iff_not_dvd.mpr (mem_filter.mp hx).2).symm⟩
  apply loss (by linarith only [hl]) np (Nat.cast_pos.mpr j) mp (Nat.cast_nonneg (window n m)) _ ap low up tm lm
    log marks good
  rw [←Real.rpow_add (zero_lt_one.trans_le lp),show (2:ℝ)/3 + 1/3 = 1 by norm_num,Real.rpow_one]

end Six.CycleShortBudget
end
end

section
/- Six/CycleLift.lean -/
/-!
# Lifting conjugates of a bounded power

The argument of paper.tex, lines 177–193 and 3244. Only the primes dividing the
remaining exponent are used. The separation and mark thresholds are independent
parameters, so the same estimate applies at both fixed-letter thresholds.
-/

open Finset Equiv Function
open Six.CycleRoots

namespace Six.CycleLift

variable {α : Type*} [Fintype α]

/-- Each mark persists under every positive power. -/
theorem mark_pow_le (v : Perm α) (p : ℕ) {i : ℕ} (hi : 0 < i) :
    (mark v p).card ≤ (mark (v ^ i) p).card := by
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [Perm.coe_pow, minimalPeriod_iterate_eq_div_gcd hi.ne']
  exact Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    (mem_filter.mp hx).2

/-- Raising to a power prime to p cannot create new p-marks. -/
theorem mark_pullback (v : Perm α) {q p : ℕ} (h : q.Coprime p) :
    (mark (v ^ q) p).card ≤ (mark v p).card := by
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hd : minimalPeriod v x ∣ q * minimalPeriod (v ^ q) x := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, iterate_mul,
      ← Perm.coe_pow]
    exact isPeriodicPt_minimalPeriod _ _
  exact Nat.Coprime.of_dvd_left hd (h.mul_left (mem_filter.mp hx).2)

omit [Fintype α] in
theorem period_conj (v g : Perm α) (x : α) :
    minimalPeriod (g * v * g⁻¹) (g x) = minimalPeriod v x := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro k
  simp only [IsPeriodicPt, IsFixedPt, ← Perm.coe_pow, conj_pow, Perm.mul_apply,
    show g⁻¹ (g x) = x from g.symm_apply_apply x, g.injective.eq_iff]

theorem mark_conj_le (v g : Perm α) (p : ℕ) :
    (mark v p).card ≤ (mark (g * v * g⁻¹) p).card := by
  apply card_le_card_of_injOn g _ g.injective.injOn
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [period_conj]
  exact (mem_filter.mp hx).2

variable [DecidableEq α]

/-- The comparison is needed only between conjugates of the same exponent. -/
def Separated (Y : Finset (Perm α)) (a D : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ a → ∀ v ∈ Y, ∀ w ∈ Y, v ^ i ≠ w ^ i →
    (univ.filter fun x => (v ^ i) x = (w ^ i) x).card ≤ D

/-- Count all roots by repeatedly peeling off one prime factor. -/
theorem lift_roots {Y : Finset (Perm α)} {a M D : ℕ}
    (hn : 0 < Fintype.card α) (hgap : Fintype.card α * D < M ^ 2)
    (j : ℕ) (ha : 0 < a) (haj : a ≤ 2 ^ j)
    (hmark : ∀ v ∈ Y, ∀ p : ℕ, p.Prime → p ∣ a → M ≤ (mark v p).card)
    (hsep : Separated Y a D) :
    Y.card ≤ (Fintype.card α ^ 2) ^ j * (Y.image fun v => v ^ a).card := by
  induction j generalizing Y a with
  | zero =>
    have : a = 1 := by rw [pow_zero] at haj; omega
    simp [this]
  | succ j ih =>
    by_cases ha1 : a = 1
    · simp only [ha1, pow_one, image_id']
      exact Nat.le_mul_of_pos_left _ (pow_pos (pow_pos hn _) _)
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ha1
    have he := Nat.mul_div_cancel' hd
    have hq : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hd) hp.pos
    have hqj : a / p ≤ 2 ^ j := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      exact (Nat.mul_le_mul_right _ hp.two_le).trans
        (he.le.trans (haj.trans_eq (pow_succ' _ _)))
    let Z := Y.image fun v => v ^ p
    have hc : Y.card ≤ Fintype.card α ^ 2 * Z.card := by
      refine card_le_mul_card_image (f := fun v => v ^ p) Y _ ?_
      intro z _
      refine few_roots _ z p M D hgap (fun _ hv => (mem_filter.mp hv).2)
        (fun v hv => hmark v (mem_filter.mp hv).1 p hp hd) ?_
      intro v hv w hw hvw
      simpa using hsep 1 one_pos ha v (mem_filter.mp hv).1 w (mem_filter.mp hw).1
        (by simpa using hvw)
    have hs : Separated Z (a / p) D := by
      intro i hi hiq v hv w hw hvw
      obtain ⟨v, hv', rfl⟩ := mem_image.mp hv
      obtain ⟨w, hw', rfl⟩ := mem_image.mp hw
      rw [← pow_mul, ← pow_mul] at hvw
      simp only [← pow_mul]
      exact hsep _ (Nat.mul_pos hp.pos hi) ((Nat.mul_le_mul_left p hiq).trans_eq he)
        v hv' w hw' hvw
    have hnext := ih (Y := Z) hq hqj (by
      intro v hv q hprime hdiv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      exact (hmark w hw q hprime (hdiv.trans (Nat.div_dvd_of_dvd hd))).trans
        (mark_pow_le w q hp.pos)) hs
    unfold Z at hnext
    rw [image_image, show ((fun v : Perm α => v ^ (a / p)) ∘ (fun v => v ^ p)) =
        (fun v => v ^ a) by
      funext v
      simp only [Function.comp_apply, ← pow_mul, he]] at hnext
    rw [pow_succ', mul_assoc]
    exact hc.trans (Nat.mul_le_mul_left _ hnext)

/-- Conjugates by the words in A. -/
def orbit (A : Finset (Perm α)) (v : Perm α) : Finset (Perm α) :=
  A.image fun g => g * v * g⁻¹

theorem orbit_pow (A : Finset (Perm α)) (v : Perm α) (q : ℕ) :
    ((orbit A v).image fun w => w ^ q) = orbit A (v ^ q) := by
  unfold orbit
  rw [image_image]
  simp only [Function.comp_def, conj_pow]

/-- Agreement bounds on bounded conjugates, including the end exponent. -/
def ConjSeparated (A : Finset (Perm α)) (u : Perm α) (d D : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ d → ∀ v ∈ orbit A (u ^ i), ∀ w ∈ orbit A (u ^ i), v ≠ w →
    (univ.filter fun x => v x = w x).card ≤ D

/-- The lift runs via c = gcd(b,d). No balance is required for u itself. -/
theorem conjugates_le {A : Finset (Perm α)} {u : Perm α} {b d M D j : ℕ}
    (hn : 0 < Fintype.card α) (hgap : Fintype.card α * D < M ^ 2)
    (hd : 0 < d) (hdj : d ≤ 2 ^ j)
    (hmark : ∀ p : ℕ, p.Prime → M ≤ (mark (u ^ b) p).card)
    (hsep : ConjSeparated A u d D) :
    (orbit A (u ^ b)).card ≤ (Fintype.card α ^ 2) ^ j * (orbit A (u ^ d)).card := by
  let c := Nat.gcd b d
  have hc : 0 < c := Nat.gcd_pos_of_pos_right b hd
  have hcb : c ∣ b := Nat.gcd_dvd_left _ _
  have hcd : c ∣ d := Nat.gcd_dvd_right _ _
  have hcpr : (b / c).Coprime (d / c) := Nat.coprime_div_gcd_div_gcd hc
  have hq := Nat.div_pos (Nat.le_of_dvd hd hcd) hc
  have hm : ∀ v ∈ orbit A (u ^ c), ∀ p : ℕ, p.Prime → p ∣ d / c → M ≤ (mark v p).card := by
    intro v hv p hp hpd
    obtain ⟨g, _, rfl⟩ := mem_image.mp hv
    have h := mark_pullback (u ^ c) (hcpr.of_dvd_right hpd)
    rw [← pow_mul, Nat.mul_div_cancel' hcb] at h
    exact ((hmark p hp).trans h).trans (mark_conj_le _ _ _)
  have hs : Separated (orbit A (u ^ c)) (d / c) D := by
    intro i hi hiq v hv w hw hvw
    have step (z : Perm α) (hz : z ∈ orbit A (u ^ c)) : z ^ i ∈ orbit A (u ^ (c * i)) := by
      rw [pow_mul, ← orbit_pow]
      exact mem_image_of_mem _ hz
    exact hsep _ (Nat.mul_pos hc hi) ((Nat.mul_le_mul_left c hiq).trans_eq
      (Nat.mul_div_cancel' hcd)) _ (step v hv) _ (step w hw) hvw
  have h := lift_roots hn hgap j hq ((Nat.div_le_self d c).trans hdj) hm hs
  rw [orbit_pow, ← pow_mul u, Nat.mul_div_cancel' hcd] at h
  have hle := card_image_le (s := orbit A (u ^ c)) (f := fun v => v ^ (b / c))
  rw [orbit_pow, ← pow_mul u, Nat.mul_div_cancel' hcb] at hle
  exact hle.trans h

/-- Conjugators in any ball A with A⁻¹A contained in B. -/
theorem conjugators_le {A B : Finset (Perm α)} {u : Perm α} {b d M D j : ℕ}
    (hn : 0 < Fintype.card α) (hgap : Fintype.card α * D < M ^ 2)
    (hd : 0 < d) (hdj : d ≤ 2 ^ j)
    (hmark : ∀ p : ℕ, p.Prime → M ≤ (mark (u ^ b) p).card)
    (hsep : ConjSeparated A u d D)
    (hdiff : ∀ g ∈ A, ∀ h ∈ A, g⁻¹ * h ∈ B) :
    A.card ≤ (B.filter fun z => z * u ^ b = u ^ b * z).card *
      ((Fintype.card α ^ 2) ^ j * (orbit A (u ^ d)).card) := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (conjugates_le hn hgap hd hdj hmark hsep))
  refine card_le_mul_card_image (f := fun g => g * u ^ b * g⁻¹) A _ ?_
  intro w hw
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hw
  apply card_le_card_of_injOn (fun h => g⁻¹ * h) _ (mul_right_injective _).injOn
  intro h hh
  obtain ⟨hh, he⟩ := mem_filter.mp hh
  refine mem_filter.mpr ⟨hdiff g hg h hh, ?_⟩
  change g⁻¹ * h * u ^ b = u ^ b * (g⁻¹ * h)
  have h' := congrArg (fun z => g⁻¹ * z * h) he
  simpa [mul_assoc] using h'

end Six.CycleLift
end

section
/- Six/CycleRootThreshold.lean -/
/-! The original and enlarged fixed-letter thresholds in paper.tex, lines 182 and 3244. -/

open Finset Equiv

namespace Six.CycleRootThreshold

/-- Rounding the number of marks upwards and the separation cut-off downwards
preserves the strict gap used by the incidence estimate. -/
theorem gap {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : r ≤ 808 / 1000) :
    n * ⌊(n : ℝ) ^ r⌋₊ < ⌈2 * (n : ℝ) ^ (95 / 100 : ℝ)⌉₊ ^ 2 := by
  have ho : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le ho
  have hmark := Real.rpow_pos_of_pos hp (95 / 100)
  have hlt : (n : ℝ) * ⌊(n : ℝ) ^ r⌋₊ < (⌈2 * (n : ℝ) ^ (95 / 100 : ℝ)⌉₊ : ℝ) ^ 2 := by
    calc
      _ ≤ (n : ℝ) * (n : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_pos_of_pos hp _).le) hp.le
      _ = (n : ℝ) ^ (r + 1) := by rw [Real.rpow_add_one hp.ne', mul_comm]
      _ ≤ (n : ℝ) ^ ((95 / 100 : ℝ) * ((2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ho (by norm_num; linarith)
      _ = ((n : ℝ) ^ (95 / 100 : ℝ)) ^ 2 := Real.rpow_mul_natCast hp.le _ _
      _ < _ := pow_lt_pow_left₀ (lt_of_lt_of_le (by linarith only [hmark] :
        (n : ℝ) ^ (95 / 100 : ℝ) < 2 * (n : ℝ) ^ (95 / 100 : ℝ)) (Nat.le_ceil _))
        hmark.le (by decide)
  exact_mod_cast hlt

theorem few_roots_real {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (Perm α)) (w : Perm α) (p : ℕ) (hn : 1 ≤ Fintype.card α)
    {r : ℝ} (hr : r ≤ 808 / 1000) (hpow : ∀ v ∈ S, v ^ p = w)
    (hmark : ∀ v ∈ S, 2 * (Fintype.card α : ℝ) ^ (95 / 100 : ℝ) ≤
      (CycleRoots.mark v p).card)
    (hsep : ∀ v ∈ S, ∀ u ∈ S, v ≠ u →
      ((univ.filter (fun x => v x = u x)).card : ℝ) ≤ (Fintype.card α : ℝ) ^ r) :
    S.card ≤ (Fintype.card α) ^ 2 :=
  CycleRoots.few_roots S w p _ _ (gap hn hr) hpow
    (fun v hv => Nat.ceil_le.mpr (hmark v hv))
    (fun v hv u hu hne => Nat.le_floor (hsep v hv u hu hne))

end Six.CycleRootThreshold
end
