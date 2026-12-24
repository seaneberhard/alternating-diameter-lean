import Improved.Trial

/-!
# Removing common divisors of the periods

When fewer than 2 n^0.95 letters have period prime to p, raise the
permutation to the pth power. The product b of the primes removed
divides every original period except on a negligible set of letters.
On this set's complement the new periods are exactly b times shorter.
-/

noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Code
variable {n a b p : ℕ} {w u v : A n} {x : Fin n}

def marks (w : A n) (p : ℕ) := univ.filter fun x => ¬ p ∣ period w x

def Balanced (w : A n) : Prop :=
  ∀ p : ℕ, p.Prime → 2*(n:ℝ)^(95/100:ℝ) ≤ (marks w p).card

lemma Balanced.power (hw : Balanced w) {a : ℕ} (ha : 0 < a) : Balanced (w^a) := by
  intro p hp
  refine (hw p hp).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,fun h =>
    (mem_filter.mp hx).2 (h.trans (period_pow_dvd w x ha))⟩

lemma period_signal (v w : A n) (x : Fin n) : period (signal w v) (v.val x) = period w x := by
  have e (j : ℕ) : period (signal w v) (v.val x) ∣ j ↔ period w x ∣ j := by
    rw [←period_dvd,←period_dvd,signal,conj_pow]
    simp [Perm.mul_apply]
  exact Nat.dvd_antisymm ((e _).mpr dvd_rfl) ((e _).mp dvd_rfl)

lemma Balanced.signal (hw : Balanced w) (v : A n) : Balanced (Babai.Alt.signal w v) := by
  intro p hp
  refine (hw p hp).trans (Nat.cast_le.mpr ?_)
  apply card_le_card_of_injOn (fun x => v.val x) _ v.val.injective.injOn
  intro z hz
  simp only [Finset.mem_coe,marks,mem_filter,mem_univ,true_and] at hz ⊢
  simpa only [period_signal,Equiv.symm_apply_apply] using hz

lemma common_root (hp : p.Prime) (e : u^p = v^p)
    (hu : ¬ p ∣ period u x) (hv : ¬ p ∣ period v x) : u.val x = v.val x := by
  have hc := (hp.coprime_iff_not_dvd.mpr hu).mul_right (hp.coprime_iff_not_dvd.mpr hv)
  obtain ⟨b,hb,he⟩ := Nat.chineseRemainder hc 0 1
  obtain ⟨a,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hb
  have h := congrArg (fun z : A n => (z^a).val x) e
  change ((u^p)^a).val x = ((v^p)^a).val x at h
  rwa [←pow_mul,←pow_mul,period_congr (w:=u) (he.of_dvd (dvd_mul_right _ _)),
    period_congr (w:=v) (he.of_dvd (dvd_mul_left _ _)),pow_one,pow_one] at h


structure Reduced (u : A n) (b : ℕ) : Prop where
  pos : 0 < b
  top : b ≤ n
  balance : Balanced (u^b)
  common : ∃ E : Finset (Fin n), 10^8*E.card ≤ n ∧
    ∀ x ∉ E, b * period (u^b) x = period u x

lemma marks_budget (hn : Room n) :
    10^8 * (⌈6*log (n:ℝ)⌉₊ * (2*(n:ℝ)^(95/100:ℝ))) ≤ n := by
  have p := hn.plus
  have h : (⌈6*log (n:ℝ)⌉₊:ℝ) ≤ 7*log (n:ℝ) := by
    linarith only [hn.long,Nat.ceil_lt_add_one (by positivity : 0 ≤ 6*log (n:ℝ))]
  have q : 14*10^8*log (n:ℝ) ≤ log (n:ℝ)^10 := by
    rw [show (10:ℕ) = 9+1 by decide,pow_succ]
    exact mul_le_mul_of_nonneg_right (le_trans (by linarith only [hn.long])
      (le_self_pow₀ (by linarith only [hn.long] : 1 ≤ log (n:ℝ)) (by decide : (9:ℕ) ≠ 0))) p.le
  have np := hn.pos
  have z := hn.power (x:=95/100) (y:=1) (by norm_num)
  rw [rpow_one] at z
  linarith only [z,mul_le_mul_of_nonneg_right h (rpow_pos_of_pos np (95/100)).le,
    mul_le_mul_of_nonneg_right q (rpow_pos_of_pos np (95/100)).le]

theorem balance (hn : Room n) (u : A n) : ∃ b, Reduced u b := by
  let k := ⌈6*log (n:ℝ)⌉₊
  let P := 2*(n:ℝ)^(95/100:ℝ)
  have np := hn.pos
  have pp : 0 < P := by unfold P;positivity
  have cap : n < 2^k := by
    suffices (n:ℝ) < 2^k by exact_mod_cast this
    rw [← log_lt_log_iff np (by positivity),log_pow]
    have c : 6*log (n:ℝ) ≤ (k:ℝ) := Nat.le_ceil _
    linarith only [c,hn.plus,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg (α:=ℝ) k)]
  have bound (i : ℕ) (hi : i ≤ k) {E : Finset (Fin n)} (he : (E.card:ℝ) ≤ i*P) :
      10^8*E.card ≤ n := by
    exact_mod_cast ((mul_le_mul_of_nonneg_left (he.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) pp.le))
      (by positivity : (0:ℝ) ≤ 10^8)).trans (marks_budget hn))
  let rec stop {i b : ℕ} (hi : i ≤ k) (hb : 2^i ≤ b) (E : Finset (Fin n))
      (he : (E.card:ℝ) ≤ i*P) (good : ∀ x ∉ E, b * period (u^b) x = period u x) :
      ∃ d, Reduced u d := by
    have few := bound i hi he
    have small : E.card < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      have := hn.size;omega
    obtain ⟨x,hx⟩ : ∃ x, x ∉ E := by
      by_contra! h
      exact small.not_ge (by rw [← Finset.card_univ]; exact card_le_card (fun x _ => h x))
    have top : b ≤ n := (Nat.le_mul_of_pos_right _ (period_pos _ _)).trans
      ((good x hx).le.trans (period_le _ _))
    have bp : 0 < b := lt_of_lt_of_le (by positivity) hb
    by_cases h : Balanced (u^b)
    · exact ⟨b,bp,top,h,E,few,good⟩
    unfold Balanced at h
    push Not at h
    obtain ⟨p,hp,hm⟩ := h
    have more : i < k := lt_of_not_ge (fun h => cap.not_ge
      ((Nat.pow_le_pow_right (by decide) h).trans (hb.trans top)))
    let Y := marks (u^b) p
    refine stop more (b:=b*p) (by rw [pow_succ]; exact Nat.mul_le_mul hb hp.two_le)
      (E ∪ Y) ?_ ?_
    · have s : ((E ∪ Y).card:ℝ) ≤ E.card + (Y.card:ℝ) := by exact_mod_cast card_union_le E Y
      rw [Nat.cast_succ]
      change (Y.card:ℝ) < P at hm
      linarith only [s,he,hm]
    intro y hy
    have hy' := not_or.mp (mt mem_union.mpr hy)
    have f : p ∣ period (u^b) y := by
      by_contra c
      exact hy'.2 (mem_filter.mpr ⟨mem_univ _,c⟩)
    rw [pow_mul,period_pow _ _ hp.pos,Nat.gcd_eq_right f,mul_assoc,
      Nat.mul_div_cancel' f,good y hy'.1]
  termination_by k-i
  decreasing_by omega
  exact stop (i:=0) (b:=1) (by omega) (by simp) ∅ (by simp) (by simp)

end Diameter250.Code
