import Reduction.Conjugates

noncomputable section -- Babai.SparsePowers
/-! Removing frequent prime factors by descent on the product of all point periods.
No estimate on primes or asymptotic probability is needed. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

def multiples (w : A n) (p : ℕ) := Finset.univ.filter fun x => p ∣ period w x

@[simp] lemma mem_multiples {p : ℕ} : x ∈ multiples w p ↔ p ∣ period w x := by
  simp [multiples]

def Sparse (w : A n) : Prop := ∀ p : ℕ, p.Prime → 10 * (multiples w p).card < n

def productPeriods (w : A n) := ∏ x, period w x

lemma product_pos (w : A n) : 0 < productPeriods w :=
  Finset.prod_pos fun x _ => period_pos w x

lemma product_le (w : A n) : productPeriods w ≤ n^n := by
  simpa only [productPeriods,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod' (s:=Finset.univ) (fun x _ => period_le w x))

lemma product_powers (w : A n) {p : ℕ} (hp : 0 < p) :
    p^(multiples w p).card * productPeriods (w^p) ≤ productPeriods w := by
  rw [← Finset.prod_const,multiples,Finset.prod_filter,productPeriods,productPeriods,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro x _
  by_cases h : p ∣ period w x
  · simp only [h,↓reduceIte,period_pow w x hp,Nat.gcd_eq_right h,Nat.mul_div_cancel' h,le_rfl]
  simp only [h,↓reduceIte,one_mul]
  exact Nat.le_of_dvd (period_pos _ _) (period_pow_dvd w x hp)

lemma product_step (w : A n) {p : ℕ} (hp : 0 < p) (h : n ≤ 10 * (multiples w p).card) :
    p^n * productPeriods (w^p)^10 ≤ productPeriods w^10 := by
  have ht := Nat.pow_le_pow_left (product_powers w hp) 10
  rw [mul_pow,← pow_mul,mul_comm (multiples w p).card] at ht
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h)).trans ht

lemma sparse_aux (hn : 0 < n) (d : ℕ) (w : A n) (hd : productPeriods w^10 = d) :
    ∃ b : ℕ, 0 < b ∧ b^n ≤ d ∧ Sparse (w^b) := by
  induction d using Nat.strong_induction_on generalizing w with
  | h d ih =>
    by_cases h : Sparse w
    · have he := pow_pos (product_pos w) 10
      exact ⟨1,one_pos,by rw [one_pow,← hd];exact he,by rwa [pow_one]⟩
    unfold Sparse at h
    push Not at h
    obtain ⟨p,hp,hp'⟩ := h
    have ht := (product_step w hp.pos hp').trans hd.le
    have hs : productPeriods (w^p)^10 < d :=
      lt_of_lt_of_le (lt_mul_of_one_lt_left (pow_pos (product_pos _) _)
        (one_lt_pow₀ hp.one_lt hn.ne')) ht
    obtain ⟨a,ha,ha',e⟩ := ih _ hs (w^p) rfl
    exact ⟨p*a,Nat.mul_pos hp.pos ha,by rw [mul_pow];exact (Nat.mul_le_mul_left _ ha').trans ht,
      by rwa [pow_mul]⟩

theorem sparse_power (hn : 0 < n) (w : A n) :
    ∃ b : ℕ, 0 < b ∧ b ≤ n^10 ∧ Sparse (w^b) := by
  obtain ⟨b,hb,hs,h⟩ := sparse_aux hn _ w rfl
  refine ⟨b,hb,(Nat.pow_le_pow_iff_left hn.ne').mp ?_,h⟩
  have hh := hs.trans (Nat.pow_le_pow_left (product_le w) 10)
  rwa [← pow_mul, mul_comm n, pow_mul] at hh

theorem Sparse.power (hw : Sparse w) {a : ℕ} (ha : 0 < a) : Sparse (w^a) := by
  intro p hp
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Finset.card_le_card ?_)) (hw p hp)
  exact fun x hx => mem_multiples.mpr ((mem_multiples.mp hx).trans (period_pow_dvd w x ha))

end Babai.Alt
end

noncomputable section -- Babai.CommutePowers
/-! Short centralisers of powers. We peel off one prime at a time.
The CRT exponent is used only to compare actions on points, never to bound word length. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {a b d p N : ℕ}

lemma cancel_on_point (h : v*w^p = w^p*v) (hp : p.Prime)
    (hx : ¬ p ∣ period w x) (hy : ¬ p ∣ period w (v.val x)) :
    v.val (w.val x) = w.val (v.val x) := by
  have hc := (hp.coprime_iff_not_dvd.mpr hx).mul_right (hp.coprime_iff_not_dvd.mpr hy)
  obtain ⟨b,hb,he⟩ := Nat.chineseRemainder hc 0 1
  obtain ⟨a,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hb
  have e := commutes_apply h a x
  rw [← pow_mul,period_congr (he.of_dvd (dvd_mul_right _ _)),
    period_congr (he.of_dvd (dvd_mul_left _ _)),pow_one] at e
  exact e

lemma Sparse.few_disagreements (hw : Sparse w) (h : v*w^p = w^p*v) (hp : p.Prime) :
    5 * (moved (switch v w)).card < n := by
  let D := multiples w p
  have hs : moved (switch v w) ⊆ D ∪ D.map v.val.symm.toEmbedding := by
    intro x hx
    rw [switch_mem_iff] at hx
    rw [Finset.mem_union,Finset.mem_map_equiv,Equiv.symm_symm]
    by_contra! h'
    exact hx (cancel_on_point h hp (mt mem_multiples.mpr h'.1) (mt mem_multiples.mpr h'.2))
  have hc := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [Finset.card_map] at hc
  have hD : 10*D.card < n := hw _ hp
  omega

def Isolated (S : Finset (A n)) (r : ℝ) : Prop :=
  ∀ w ∈ ball S r, w ≠ 1 → 2 * (fixed w).card < n

lemma Isolated.mono (h : Isolated S r) (hs : s ≤ r) : Isolated S s :=
  fun _ hw => h _ (ball_mono hs hw)

def ShortPowers (S : Finset (A n)) (r : ℝ) (w : A n) (N : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a ≤ N → w^a ∈ ball S r

lemma ShortPowers.mono (h : ShortPowers S r w N) (hs : r ≤ s) : ShortPowers S s w N :=
  fun j hj hj' => ball_mono hs (h j hj hj')

lemma Sparse.strip (hw : Sparse w) (hiso : Isolated S (14*r)) (hr : 0 ≤ r)
    (hB : ShortPowers S r w N) (hv : v ∈ ball S (6*r))
    (ha : 0 < a) (ha' : a ≤ N) (h : v*w^a = w^a*v) : v*w = w*v := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases he : a = 1
    · rwa [he,pow_one] at h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    have hd0 := Nat.div_pos (Nat.le_of_dvd ha hd) hp.pos
    have hd1 := Nat.div_lt_self ha hp.one_lt
    apply ih (a/p) hd1 hd0 (hd1.le.trans ha')
    by_contra hn
    have hm : switch v (w^(a/p)) ∈ ball S (14*r) := by
      rw [show 14*r = 2*(6*r)+2*r by ring]
      exact switch_length (by positivity) hr hv (hB _ hd0 (hd1.le.trans ha'))
    have he' : v * (w^(a/p))^p = (w^(a/p))^p * v := by rwa [← pow_mul,Nat.div_mul_cancel hd]
    have hm' := (hw.power hd0).few_disagreements he' hp
    have hfu := hiso _ hm (switch_nontrivial hn)
    have hf := fixed_count (switch v (w^(a/p)))
    omega

theorem Sparse.commuters_eq (hw : Sparse w) (hiso : Isolated S (14*r)) (hr : 0 ≤ r)
    (hB : ShortPowers S r w N) (ha : 0 < a) (ha' : a ≤ N) :
    commuters S (6*r) (w^a) = commuters S (6*r) w := by
  ext v
  rw [mem_commuters,mem_commuters]
  exact ⟨fun ⟨hv,h⟩ => ⟨hv,hw.strip hiso hr hB hv ha ha' h⟩,
    fun ⟨hv,h⟩ => ⟨hv,(Commute.pow_right h a).eq⟩⟩

theorem Sparse.thin (hw : Sparse w) (hiso : Isolated S (14*r)) (hr : 0 ≤ r)
    (hB : ShortPowers S r w N) (ha : 0 < a) (ha' : a ≤ N) (h : ThinCentralizer S w r) :
    ThinCentralizer S (w^a) r := by
  unfold ThinCentralizer
  rw [hw.commuters_eq hiso hr hB ha ha']
  exact h

end Babai.Alt
end

noncomputable section -- Babai.Order
/-! Ordering a short word by prescribing a disjoint collection of cycles. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {M a : ℕ}

lemma Level.realise {X : Type} [Fintype X] [Nonempty X] (h : Level S r k)
    (hc : Fintype.card X ≤ k) (f : Perm X) :
    ∃ w ∈ ball S r, ∃ e : X ↪ Fin n, ∀ x, w.val (e x) = e (f x) := by
  have hkn := h.1
  let d := Fintype.equivFin X
  let e := d.toEmbedding.trans (Fin.castLEEmb (by omega : Fintype.card X ≤ n))
  let x := d.symm.toEmbedding.trans e
  let y := d.symm.toEmbedding.trans (f.toEmbedding.trans e)
  obtain ⟨w,hw,he⟩ := (h.restrict hc).transport Fintype.card_pos x y
  refine ⟨w,hw,e,fun z => ?_⟩
  have eq := congrArg (fun t : Tuples n (Fintype.card X) => t (d z)) he
  change w.val (e (d.symm (d z))) = e (f (d.symm (d z))) at eq
  rwa [d.symm_apply_apply] at eq

abbrev Rows (M : ℕ) := Σ i : Fin M, Fin (i.val+1)

def rotate (M : ℕ) : Perm (Rows M) :=
  Equiv.sigmaCongrRight fun i : Fin M => Equiv.addRight (1 : Fin (i.val+1))

lemma rows_card (M : ℕ) : Fintype.card (Rows M) ≤ M^2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simpa only [Finset.card_univ,Fintype.card_fin,smul_eq_mul,sq] using
    (Finset.sum_le_card_nsmul Finset.univ (fun i : Fin M => i.val+1) M fun i _ => i.isLt)

open scoped Fin.NatCast in
lemma multiple_all {e : Rows M ↪ Fin n} (h : ∀ x, w.val (e x) = e (rotate M x))
    (ha : w^a = 1) {d : ℕ} (hd : 0 < d) (hd' : d ≤ M) : d ∣ a := by
  cases d with
  | zero => omega
  | succ d =>
    let i : Fin M := ⟨d,hd'⟩
    have hw (j : ℕ) : (w^j).val (e ⟨i,0⟩) = e ⟨i,Nat.cast j⟩ := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ',Subgroup.coe_mul,Perm.mul_apply,ih,h,Nat.cast_succ]
        rfl
    have hz := hw a
    rw [ha] at hz
    have eq : (Nat.cast a : Fin (i.val+1)) = 0 :=
      eq_of_heq (Sigma.mk.inj (e.injective hz.symm)).2
    exact Fin.natCast_eq_zero.mp eq

lemma choose_multiple (hM : 0 < M) (h : ∀ d : ℕ, 0 < d → d ≤ M → d ∣ a)
    (hj : j ≤ M) : M.choose j ∣ a := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd a _).mpr
  intro p t hp hd
  apply h _ (pow_pos hp.pos _)
  have ht := (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hj).ne').mp hd
  exact (Nat.pow_le_pow_right hp.pos ht).trans (Nat.pow_factorization_choose_le hM)

lemma binom_lower (M : ℕ) : 2^M ≤ M.centralBinom := by
  induction M with
  | zero => simp
  | succ M ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos M)
    rw [Nat.succ_mul_centralBinom_succ,pow_succ']
    calc
      _ ≤ (M+1)*(2*M.centralBinom) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = 2*(M+1)*M.centralBinom := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

theorem Level.high_order (h : Level S r k) (hM : 0 < M) (hc : (2*M)^2 ≤ k) :
    ∃ w ∈ ball S r, ∀ a : ℕ, 0 < a → w^a = 1 → 2^M ≤ a := by
  have hne : Nonempty (Rows (2*M)) := ⟨⟨⟨0,by omega⟩,0⟩⟩
  obtain ⟨w,hw,e,hx⟩ := h.realise ((rows_card _).trans hc) (rotate (2*M))
  refine ⟨w,hw,fun a ha he => (binom_lower M).trans (Nat.le_of_dvd ha ?_)⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact choose_multiple (by omega) (fun _ => multiple_all hx he) (by omega)

end Babai.Alt
end

noncomputable section -- Babai.Family
/-! A single family of powers, shared by all subsequent radii. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {a b m N K : ℕ}

lemma order_parameter (hn : 1 ≤ n) (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ)) :
    ∃ M : ℕ, 0 < M ∧ (2*M)^2 ≤ start n ∧ n^(K+10) < 2^M := by
  have hn0 : (0:ℝ) < n := by positivity
  have hL0 : 1 ≤ log (n:ℝ) := by linarith [(Nat.cast_nonneg (α:=ℝ) K)]
  let t := 3*((K:ℝ)+10)*log (n:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hM := Nat.le_ceil t
  refine ⟨⌈t⌉₊,Nat.ceil_pos.mpr ht,?_,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    rw [show log (n:ℝ)^4 = (log (n:ℝ)^2)^2 by ring]
    apply pow_le_pow_left₀ (by positivity)
    have hh := Nat.ceil_lt_add_one ht.le
    unfold t at hh
    nlinarith [mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ log (n:ℝ)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (by linarith : 0 ≤ log (n:ℝ))]
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  have hl2 : 1/2 ≤ log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this
    linarith
  have h := mul_le_mul hM hl2 (by norm_num) (Nat.cast_nonneg _)
  unfold t at h ht
  linarith

structure Family (w : A n) (N m : ℕ) : Prop where
  enough : n ≤ N
  sparse : Sparse w
  nontriv : ∀ a : ℕ, 0 < a → a ≤ N → w^a ≠ 1
  maximum : ∀ a : ℕ, 0 < a → a ≤ N → (fixed (w^a)).card ≤ m
  witness : ∃ a : ℕ, 0 < a ∧ a ≤ N ∧ (fixed (w^a)).card = m

lemma family_exists (h : Sparse w) (hen : n ≤ N) (hn : 0 < n)
    (hp : ∀ a : ℕ, 0 < a → a ≤ N → w^a ≠ 1) :
    ∃ m, Family w N m := by
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image (Finset.Icc 1 N)
    (fun a => (fixed (w^a)).card) (Finset.nonempty_Icc.mpr (hn.trans_le hen))
  obtain ⟨ha,ha'⟩ := Finset.mem_Icc.mp ha
  exact ⟨_,hen,h,hp,fun b hb hb' => hmax b (Finset.mem_Icc.mpr ⟨hb,hb'⟩),a,ha,ha',rfl⟩

theorem choose_family (hK : 1 ≤ K) (hn : 1 ≤ n) (hL : 8*((K:ℝ)+10) ≤ log (n:ℝ))
    (hr : 0 ≤ r) (h : Level S r (start n)) :
    ∃ w : A n, ∃ m, Family w (n^K) m ∧ ShortPowers S ((n:ℝ)^(K+10)*r) w (n^K) := by
  obtain ⟨M,hM,hm,ht⟩ := order_parameter hn hL
  obtain ⟨u,hu,ho⟩ := h.high_order hM hm
  obtain ⟨b,hb,hb',hs⟩ := sparse_power hn u
  have hle (a : ℕ) (ha : a ≤ n^K) : b*a ≤ n^(K+10) := by
    rw [add_comm K,pow_add]
    exact Nat.mul_le_mul hb' ha
  have he : n ≤ n^K := by simpa using Nat.pow_le_pow_right (n:=n) hn hK
  obtain ⟨m,hf⟩ := family_exists hs he hn (fun a ha ha' he' =>
    (ht.trans_le (ho (b*a) (Nat.mul_pos hb ha) (by rwa [pow_mul]))).not_ge (hle a ha'))
  refine ⟨u^b,m,hf,?_⟩
  intro a _ ha'
  rw [← pow_mul]
  exact ball_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hle a ha') hr) (mem_ball_pow hr hu)

namespace Family
variable (h : Family w N m)
include h

lemma colour_le {d : ℕ} (hd : 0 < d) (hd' : d ≤ n) :
    (colour w d).card ≤ m :=
  (Finset.card_le_card (colour_fixed (dvd_refl d))).trans (h.maximum d hd (hd'.trans h.enough))

lemma period_bound (x : Fin n) : period w x ≤ m :=
  (period_le_colour _ _).trans (h.colour_le (period_pos w x) (period_le _ _))

lemma lower : n ≤ m^2 := by
  have hc : (Finset.univ : Finset (Fin n)).card ≤ m * (Finset.Icc 1 m).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f:=period w)
      (fun x _ => Finset.mem_Icc.mpr ⟨period_pos _ _,h.period_bound x⟩) m ?_
    intro d hd
    by_cases he : d ≤ n
    · exact h.colour_le (Finset.mem_Icc.mp hd).1 he
    have hem : colour w d = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      he ((mem_colour.mp hx).symm.le.trans (period_le _ _))
    change (colour w d).card ≤ m
    rw [hem,Finset.card_empty]
    exact Nat.zero_le _
  simpa [sq] using hc

lemma root_le : √(n:ℝ) ≤ (m:ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast h.lower⟩

lemma increment (hB : ShortPowers S r w N) (hr : 0 ≤ r) (hiso : Isolated S (14*r))
    (hthin : ThinCentralizer S w r) (hn : 20 ≤ log (n:ℝ)) (hk : 1 ≤ k)
    (hkn : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ)) (hlev : Level S r k) :
    volume S r + k*log (n:ℝ)/5 ≤ volume S (18*r) := by
  obtain ⟨d,hd,hd',he⟩ := h.witness
  exact increment_of_centralizer hn hr (h.sparse.thin hiso hr hB hd hd' hthin)
    (hB d hd hd') (by rw [he];exact h.root_le) hk hkn hlev

lemma images (hB : ShortPowers S r w N) (hr : 0 ≤ r) (hiso : Isolated S (28*r))
    (hthin : ThinCentralizer S w (2*r)) {t : ℕ} (T : Fin t → Fin n)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ n) :
    ((listImages S (2*r) T (colour w d)).card:ℝ) ≤ 2 * exp (2*(volume S (36*r) - volume S r)) := by
  have h' := hd'.trans h.enough
  have hB' := hB.mono (by linarith : r ≤ 2*r)
  rw [show 28*r = 14*(2*r) by ring] at hiso
  exact fixed_lists T (h.sparse.thin hiso (by positivity) hB' hd h' hthin)
    hr (hB' d hd h') (colour_fixed (dvd_refl _))

end Family
end Babai.Alt
end

noncomputable section -- Babai.Grouping
/-!
# Cycle-length grouping without an upper sieve

The general version admits a cap of N^(1+ε). The last theorem is Lemma 9.2 of
the private manuscript with an explicit constant. The partition consists of
the nonempty fibres of a function on the positive integers up to N.
-/

open Finset
namespace Babai.Lengths
variable {N H P S p q z a b u v : ℕ}

open Real
variable {ε : ℝ}

theorem cover (hn : 2 ≤ N) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ F : Finset ℕ, (F.card:ℝ) ≤ 4800/ε^2*N/log (N:ℝ) ∧
      ∀ a ∈ Ioc 0 N, ∃ b ∈ F, 0 < b ∧ a ∣ b ∧ (b:ℝ) ≤ (N:ℝ)^(1+ε) := by
  by_cases h : 12*log 2 ≤ ε*log (N:ℝ)
  · exact hard_case hn he he' h
  have hn' : 1 < (N:ℝ) := Nat.one_lt_cast.mpr hn
  refine ⟨Ioc 0 N,?_,?_⟩
  · rw [Nat.card_Ioc,Nat.sub_zero,le_div_iff₀ (Real.log_pos hn'),mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by positivity : 0 < ε^2)]
    have hp : 0 < ε*log (N:ℝ) := mul_pos he (Real.log_pos hn')
    linarith only [mul_le_mul_of_nonneg_right he' hp.le,lt_of_not_ge h,log_two_high]
  intro a ha
  have hb := mem_Ioc.mp ha
  exact ⟨a,ha,hb.1,dvd_rfl,(Nat.cast_le.mpr hb.2).trans
    (Real.self_le_rpow_of_one_le hn'.le (by linarith))⟩

def classes (N : ℕ) (f : ℕ → ℕ) := (Ioc 0 N).image f

def block (N : ℕ) (f : ℕ → ℕ) (b : ℕ) := (Ioc 0 N).filter (fun a => f a = b)

lemma labels (hn : 2 ≤ N) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ f : ℕ → ℕ, ((classes N f).card:ℝ) ≤ 4800/ε^2*N/log (N:ℝ) ∧
      ∀ a ∈ Ioc 0 N, 0 < f a ∧ a ∣ f a ∧ (f a:ℝ) ≤ (N:ℝ)^(1+ε) := by
  obtain ⟨F,hsize,h⟩ := cover hn he he'
  have hp (a : ℕ) : ∃ b, a ∈ Ioc 0 N →
      b ∈ F ∧ 0 < b ∧ a ∣ b ∧ (b:ℝ) ≤ (N:ℝ)^(1+ε) := by
    by_cases ha : a ∈ Ioc 0 N
    · obtain ⟨b,hb⟩ := h a ha
      exact ⟨b,fun _ => hb⟩
    exact ⟨1,fun h => (ha h).elim⟩
  choose f hf using hp
  refine ⟨f,le_trans ?_ hsize,fun a ha => (hf a ha).2⟩
  exact Nat.cast_le.mpr (card_le_card (image_subset_iff.mpr (fun a ha => (hf a ha).1)))

/-- A general partition, with an explicit bound for the lcm of every class. -/
theorem grouping (hn : 2 ≤ N) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ f : ℕ → ℕ, ((classes N f).card:ℝ) ≤ 4800/ε^2*N/log (N:ℝ) ∧
      ∀ b ∈ classes N f, (((block N f b).lcm id:ℕ):ℝ) ≤ (N:ℝ)^(1+ε) := by
  obtain ⟨f,hsize,h⟩ := labels hn he he'
  refine ⟨f,hsize,?_⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  obtain ⟨hp,_,hu⟩ := h a ha
  apply le_trans _ hu
  apply Nat.cast_le.mpr
  apply Nat.le_of_dvd hp
  apply Finset.lcm_dvd
  intro c hc
  obtain ⟨hc,e⟩ := mem_filter.mp hc
  rw [←e]
  exact (h c hc).2.1

/-- Thomas's cycle-length partition, with natural logarithm. -/
theorem cycle_partition (hn : 2 ≤ N) :
    ∃ f : ℕ → ℕ, ((classes N f).card:ℝ) ≤ 4800*N/log (N:ℝ) ∧
      ∀ b ∈ classes N f, (block N f b).lcm id ≤ N^2 := by
  obtain ⟨f,h1,h2⟩ := grouping hn zero_lt_one le_rfl
  refine ⟨f,by simpa using h1,?_⟩
  intro b hb
  have h := h2 b hb
  rw [show (1+1:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,←Nat.cast_pow] at h
  exact Nat.cast_le.mp h

end Babai.Lengths
end

noncomputable section -- Babai.ColourBounds
/-! Few labels in heavy colours or in short cycles. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

open Finset
variable {t m D H N K M : ℕ}

lemma block_count {ι X : Type} [DecidableEq X] {U : Finset ι} {f : ι → Finset X}
    (hD : 0 < D) (h : ∀ T ⊆ U, T.card ≤ D → (T.biUnion f).card ≤ m) :
    D * (U.biUnion f).card ≤ (D+U.card)*m := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hs : U.card ≤ D
    · exact Nat.mul_le_mul (Nat.le_add_right _ _) (h _ (Finset.Subset.refl _) hs)
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (le_of_not_ge hs)
    have he := sdiff_ssubset hT (Finset.card_pos.mp (by omega : 0 < T.card))
    have hh := ih _ he (fun Y hy => h Y (hy.trans he.1))
    have hb := card_union_le ((U \ T).biUnion f) (T.biUnion f)
    rw [← union_biUnion,sdiff_union_of_subset hT] at hb
    refine (Nat.mul_le_mul_left D hb).trans ?_
    rw [mul_add]
    apply (Nat.add_le_add hh (Nat.mul_le_mul_left D (h T hT ht.le))).trans
    have he' := card_sdiff_add_card_eq_card hT
    rw [ht] at he'
    rw [← add_mul,add_assoc,he']

def heavy (w : A n) (H m : ℕ) : Finset (Fin n) :=
  univ.filter fun x => m < H * (colour w (period w x)).card

def shortCycles (w : A n) (t : ℕ) : Finset (Fin n) :=
  univ.filter fun x => period w x < t

namespace Family
variable (h : Family w N m)
include h

lemma fixed_union (U : Finset ℕ) (hu : ∀ a ∈ U, 0 < a ∧ a ≤ M) (hm : 0 < M)
    (hcap : M^D ≤ N) (hs : U.card ≤ D) :
    (U.biUnion fun a => fixed (w^a)).card ≤ m := by
  have hp : 0 < ∏ a ∈ U, a := prod_pos fun a ha => (hu a ha).1
  have hb : ∏ a ∈ U, a ≤ N :=
    (prod_le_pow_card U _ M fun a ha => (hu a ha).2).trans
      ((Nat.pow_le_pow_right hm hs).trans hcap)
  refine (card_le_card ?_).trans (h.maximum _ hp hb)
  intro x hx
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  rw [mem_fixed,period_dvd] at hx ⊢
  exact hx.trans (dvd_prod_of_mem _ ha)

lemma few_colours (U : Finset ℕ) (hu : U ⊆ Ioc 0 n) (hn : 0 < n)
    (hcap : n^H ≤ N) (hs : U.card ≤ H) :
    ∑ d ∈ U, (colour w d).card ≤ m := by
  have hd : (U : Set ℕ).PairwiseDisjoint (colour w) := by
    intro a _ b _ hne
    exact disjoint_left.mpr fun _ ha hb => hne ((mem_colour.mp ha).symm.trans (mem_colour.mp hb))
  rw [← card_biUnion hd]
  refine (card_le_card ?_).trans (h.fixed_union U (fun _ ha => mem_Ioc.mp (hu ha)) hn hcap hs)
  intro x hx
  obtain ⟨d,hd,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨d,hd,colour_fixed dvd_rfl hx⟩

theorem few_heavy (hn : 0 < n) (hH : 0 < H) (hcap : n^H ≤ N) :
    (heavy w H m).card ≤ m := by
  let U := (Ioc 0 n).filter fun d => m < H*(colour w d).card
  have hu : U ⊆ Ioc 0 n := filter_subset _ _
  have hs : U.card < H := by
    by_contra! hbig
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hbig
    have hb := h.few_colours T (hT.trans hu) hn hcap ht.le
    have hc : ∑ _ ∈ T, m < ∑ d ∈ T, H*(colour w d).card :=
      sum_lt_sum_of_nonempty (Finset.card_pos.mp (ht.symm ▸ hH))
        (fun _ hd => (mem_filter.mp (hT hd)).2)
    rw [sum_const,smul_eq_mul,ht,← Finset.mul_sum] at hc
    exact hc.not_ge (Nat.mul_le_mul_left H hb)
  refine (card_le_card ?_).trans (card_biUnion_le.trans (h.few_colours _ hu hn hcap hs.le))
  intro x hx
  exact mem_biUnion.mpr ⟨period w x,mem_filter.mpr ⟨mem_Ioc.mpr ⟨period_pos w x,
    period_le w x⟩,(mem_filter.mp hx).2⟩,mem_colour.mpr rfl⟩

theorem short_count (ht : 2 ≤ t) (ht' : t ≤ n) (hD : 0 < D) (hcap : n^(2*D) ≤ N) :
    (D:ℝ) * (shortCycles w t).card ≤ ((D:ℝ)+4800*t/log (t:ℝ))*m := by
  obtain ⟨f,hf,hc⟩ := Lengths.labels ht zero_lt_one le_rfl
  let U := Lengths.classes t f
  have hu (b : ℕ) (hb : b ∈ U) : 0 < b ∧ b ≤ n^2 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨hp,_,hup⟩ := hc a ha
    rw [show (1+1:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,←Nat.cast_pow] at hup
    exact ⟨hp,(Nat.cast_le.mp hup).trans (Nat.pow_le_pow_left ht' _)⟩
  have hs : shortCycles w t ⊆ U.biUnion fun b => fixed (w^b) := by
    intro x hx
    have hx' := mem_Ioc.mpr ⟨period_pos w x,le_of_lt (mem_filter.mp hx).2⟩
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem f hx',mem_fixed.mpr (period_dvd.mpr (hc _ hx').2.1)⟩
  rw [pow_mul] at hcap
  have hn : 0 < n := by omega
  have ha := block_count (U:=U) (f:=fun b => fixed (w^b)) hD
    (fun T hT => h.fixed_union T (fun b hb => hu b (hT hb)) (by positivity) hcap)
  have he := (Nat.mul_le_mul_left _ (card_le_card hs)).trans ha
  have hU : (U.card:ℝ) ≤ 4800*t/log (t:ℝ) := by simpa [U] using hf
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (add_le_add_right hU (D:ℝ)) (Nat.cast_nonneg (α:=ℝ) m))
  exact_mod_cast he

end Family
end Babai.Alt
end

noncomputable section -- Babai.Observations
/-! Graph and colour observations for short centraliser elements. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

open Finset
variable {B U : Finset (A n)} {μ : Law B} {q t m : ℕ} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

def graph (u : A n) := univ.image fun x => (x,u.val x)

@[simp] lemma mem_graph : (x,y) ∈ graph u ↔ u.val x = y := by
  simp [graph]

lemma graph_le (u : A n) : (graph u).card ≤ n := by
  simpa only [graph,card_univ,Fintype.card_fin] using
    (card_image_le (f:=fun x => (x,u.val x)) (s:=univ))

def light (w : A n) (m : ℕ) :=
  (univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 ∉ heavy w 1000000 m ∧ period w p.1 = period w p.2

@[simp] lemma mem_light :
    (x,y) ∈ light w m ↔ x ∉ heavy w 1000000 m ∧ period w x = period w y := by
  simp [light]

lemma light_le (w : A n) (m : ℕ) : 1000000*(light w m).card ≤ n*m := by
  have hb (x : Fin n) :
      ((light w m).filter fun p => p.1 = x).card ≤ m/1000000 := by
    by_cases hx : x ∈ heavy w 1000000 m
    · have he : ((light w m).filter fun p => p.1 = x) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro ⟨a,b⟩ hp
        obtain ⟨hp,e⟩ := mem_filter.mp hp
        change a = x at e
        exact (mem_light.mp hp).1 (e.symm ▸ hx)
      rw [he,card_empty]
      exact Nat.zero_le _
    have hcx : (colour w (period w x)).card ≤ m/1000000 := by
      simp only [heavy,mem_filter,mem_univ,true_and,not_lt] at hx
      rw [Nat.le_div_iff_mul_le (by decide),mul_comm]
      exact hx
    refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) hcx
    · rintro ⟨a,b⟩ hp
      obtain ⟨hp,e⟩ := mem_filter.mp hp
      exact mem_colour.mpr ((mem_light.mp hp).2.symm.trans (congrArg (period w) e))
    exact fun _ hp _ hq e =>
      Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
  have hc := card_le_mul_card_image_of_maps_to (f:=Prod.fst) (s:=light w m) (t:=univ)
    (fun _ _ => mem_univ _) (m/1000000) (fun x _ => hb x)
  rw [card_univ,Fintype.card_fin] at hc
  exact (Nat.mul_le_mul_left _ hc).trans (by
    rw [← mul_assoc,mul_comm n]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le m 1000000))

def signal (u W : A n) := W*u*W⁻¹

lemma signal_graph : (signal u W).val x = y ↔ ((W⁻¹).val x,(W⁻¹).val y) ∈ graph u := by
  rw [mem_graph]
  change W.val (u.val (W.val.symm x)) = y ↔ u.val (W.val.symm x) = W.val.symm y
  exact W.val.eq_symm_apply.symm

lemma signal_fixed : (signal u W).val x = x ↔ (W⁻¹).val x ∈ fixed u := by
  rw [signal_graph,mem_graph,mem_fixed]

def word (a b u W V : A n) := a*(V*b)*signal u W

def readLeft (Z c : A n) := Z*c⁻¹

def leftScore (T : Finset (Fin n)) (R d : A n) :=
  T.filter fun z => R.val z = d.val z

def rightScore (T : Finset (Fin n)) (w : A n) (m : ℕ) (Z V d : A n) :=
  T.filter fun z => (V.val (d.val z),Z.val z) ∈ light w m

lemma left_iff :
    z ∈ leftScore T (readLeft (word a b u W V) (V*b)) d ↔
    z ∈ T ∧ (signal u W).val (((V*b)⁻¹).val z) = ((V*b)⁻¹*(a⁻¹*d)).val z := by
  rw [leftScore,mem_filter]
  apply and_congr_right
  intro _
  change a.val ((V*b).val ((signal u W).val ((V*b).val.symm z))) = d.val z ↔
    (signal u W).val ((V*b).val.symm z) = (V*b).val.symm (a.val.symm (d.val z))
  rw [← a.val.eq_symm_apply,← (V*b).val.eq_symm_apply]

lemma right_iff (ha : a*w = w*a) :
    z ∈ rightScore T w m (word a b u W V) V d ↔
      z ∈ T ∧ (V.val (d.val z),V.val (b.val ((signal u W).val z))) ∈ light w m := by
  rw [rightScore,mem_filter,mem_light,mem_light]
  change (_ ∧ _ ∧ _ = period w (a.val (V.val (b.val ((signal u W).val z))))) ↔ _
  rw [period_commutes ha]

lemma left_true (T : Finset (Fin n)) (a b u W V : A n) :
    leftScore T (readLeft (word a b u W V) (V*b)) a =
      hits T (fixed u) ((V*b)⁻¹).val (W⁻¹) := by
  ext z
  rw [left_iff,inv_mul_cancel,mul_one,signal_fixed,hits,mem_filter]

lemma right_true (ha : a*w = w*a) :
    hits T (fixed u) (1 : Perm (Fin n)) (W⁻¹) ⊆
      rightScore T w m (word a b u W V) V b ∪
      hits (hits T (fixed u) (1 : Perm (Fin n)) (W⁻¹)) (heavy w 1000000 m) b.val V := by
  intro z hz
  by_cases h : V.val (b.val z) ∈ heavy w 1000000 m
  · exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
  apply mem_union_left
  have hfix : (signal u W).val z = z := signal_fixed.mpr (mem_filter.mp hz).2
  rw [right_iff ha,hfix,mem_light]
  exact ⟨(mem_filter.mp hz).1,h,rfl⟩

lemma left_false (h : ∀ z ∈ T, a.val z ≠ d.val z) :
    leftScore T (readLeft (word a b u W V) (V*b)) d ⊆
      matchesOn T (graph u) ((V*b)⁻¹).val ((V*b)⁻¹*(a⁻¹*d)).val W⁻¹ := by
  intro z hz
  obtain ⟨ht,he⟩ := left_iff.mp hz
  refine mem_filter.mpr ⟨ht,?_,signal_graph.mp he⟩
  intro e
  apply h z ht
  exact a.val.eq_symm_apply.mp (((V*b)⁻¹).val.injective e)

lemma right_false (ha : a*w = w*a) (h : ∀ z ∈ T, b.val z ≠ d.val z) :
    rightScore T w m (word a b u W V) V d ⊆
      matchesOn T (graph u) 1 (b⁻¹*d).val W⁻¹ ∪
      matchesOn T (light w m) d.val (b*signal u W).val V := by
  intro z hz
  obtain ⟨ht,he⟩ := (right_iff ha).mp hz
  by_cases h' : (b*signal u W).val z = d.val z
  · apply mem_union_left
    have he' : (signal u W).val z = (b⁻¹*d).val z := b.val.eq_symm_apply.mpr h'
    refine mem_filter.mpr ⟨ht,?_,signal_graph.mp he'⟩
    exact fun e => h z ht (b.val.eq_symm_apply.mp e)
  exact mem_union_right _ (mem_filter.mpr ⟨ht,Ne.symm h',he⟩)

end Babai.Alt
end

noncomputable section -- Babai.Scores
/-! Quantitative tests for the two factors of an encoded centraliser pair. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

open Finset
variable {B U : Finset (A n)} {μ : Law B} {q t m : ℕ} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

structure Sample (μ : Law B) (m t q : ℕ) : Prop where
  sc : Scales n m t q
  spread : Spread μ (fun g => g) (2*q) (n:ℝ)⁻¹

def leftTest (T : Finset (Fin n)) (q : ℕ) (a b u d : A n) (p : A n × A n) : Prop :=
  6*q ≤ (leftScore T (readLeft (word a b u p.1 p.2) (p.2*b)) d).card

def rightTest (T : Finset (Fin n)) (w : A n) (m q : ℕ) (a b u d : A n)
    (p : A n × A n) : Prop :=
  6*q ≤ (rightScore T w m (word a b u p.1 p.2) p.2 d).card

namespace Sample
variable (h : Sample μ m t q)
include h

lemma error_le : (n:ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr h.sc.n_pos)

lemma graph_bound (ht : T.card = t) (u : A n) (f g : Perm (Fin n)) :
    μ.prob (fun W => 3*q ≤ (matchesOn T (graph u) f g W⁻¹).card) ≤ 1/(n:ℝ)^2 := by
  exact h.spread.inverse.few_matches (by positivity) h.error_le le_rfl h.sc ht f g
    (by rw [mul_comm n];exact Nat.mul_le_mul h.sc.many (graph_le u))

lemma light_bound (ht : T.card = t) (w : A n) (f g : Perm (Fin n)) :
    μ.prob (fun V => 3*q ≤ (matchesOn T (light w m) f g V).card) ≤ 1/(n:ℝ)^2 :=
  h.spread.few_matches (by positivity) h.error_le le_rfl h.sc ht f g (light_le w m)

lemma fixed_bound (ht : T.card = t) (hu : (fixed u).card = m) (f : Perm (Fin n)) :
    μ.prob (fun W => (hits T (fixed u) f W⁻¹).card < 20*q) ≤ 1/100 := by
  exact h.spread.inverse.enough_hits (by have := h.sc.q_pos;omega) (by positivity)
    le_rfl h.sc ht hu f

lemma left_true_bound (ht : T.card = t) (hu : (fixed u).card = m) (a b : A n) :
    (μ.independent μ).prob (fun p => ¬ leftTest T q a b u a p) ≤ 1/100 := by
  rw [Law.independent_swap,Law.independent_prob]
  apply μ.cap
  intro V _
  refine le_trans (μ.prob_mono ?_) (h.fixed_bound ht hu ((V*b)⁻¹).val)
  intro W _ he
  change ¬ 6*q ≤ (leftScore T (readLeft (word a b u W V) (V*b)) a).card at he
  rw [left_true] at he
  omega

lemma left_false_bound (ht : T.card = t) (hwrong : ∀ z ∈ T, a.val z ≠ d.val z)
    (b u : A n) :
    (μ.independent μ).prob (leftTest T q a b u d) ≤ 2/(n:ℝ)^2 := by
  rw [Law.independent_swap,Law.independent_prob]
  apply μ.cap
  intro V _
  refine le_trans (μ.prob_mono ?_) ((h.graph_bound ht u ((V*b)⁻¹).val
    ((V*b)⁻¹*(a⁻¹*d)).val).trans (by gcongr;norm_num))
  intro W _ he
  exact (show 3*q ≤ 6*q by omega).trans ((show 6*q ≤
    (leftScore T (readLeft (word a b u W V) (V*b)) d).card from he).trans
    (card_le_card (left_false hwrong)))

lemma right_false_bound (ht : T.card = t) (ha : a*w = w*a)
    (hwrong : ∀ z ∈ T, b.val z ≠ d.val z) (u : A n) :
    (μ.independent μ).prob (rightTest T w m q a b u d) ≤ 2/(n:ℝ)^2 := by
  rw [show (2:ℝ)/(n:ℝ)^2 = 1/(n:ℝ)^2 + 1/(n:ℝ)^2 by ring]
  refine μ.conditional μ (by positivity) (h.graph_bound ht u 1 (b⁻¹*d).val) ?_
  intro W _ hW
  refine le_trans (μ.prob_mono ?_) (h.light_bound ht w d.val (b*signal u W).val)
  intro V _ he
  have hc : 6*q ≤ (rightScore T w m (word a b u W V) V d).card := he
  have hd := hc.trans ((card_le_card (right_false ha hwrong)).trans (card_union_le _ _))
  omega

lemma right_true_bound (ht : T.card = t) (hu : (fixed u).card = m)
    (hh : (heavy w 1000000 m).card ≤ m) (ha : a*w = w*a) (b : A n) :
    (μ.independent μ).prob (fun p => ¬ rightTest T w m q a b u b p) ≤ 11/1000 := by
  rw [show (11:ℝ)/1000 = 1/100 + 1/1000 by norm_num]
  refine μ.conditional μ (by norm_num) (h.fixed_bound ht hu 1) ?_
  intro W _ hW
  have hD := (Nat.mul_le_mul_left 10000 hh).trans h.sc.rare
  have hq := h.sc.q_pos
  have ht' : 0 < (hits T (fixed u) 1 W⁻¹).card := by omega
  refine le_trans (μ.prob_mono ?_) (h.spread.few_losses (by omega) h.error_le
    h.sc.n_pos hD ht' b.val)
  intro V _ he
  have hc := (card_le_card (right_true (T:=T) (V:=V) (W:=W) (m:=m) (b:=b) (u:=u)
    ha)).trans (card_union_le _ _)
  change ¬ 6*q ≤ (rightScore T w m (word a b u W V) V b).card at he
  omega

end Sample
end Babai.Alt
end

noncomputable section -- Babai.Decode
/-! A centre is decoded by two tests. There are at most n competing restrictions,
even when the short centraliser is much larger than n. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

open Finset
variable {B U : Finset (A n)} {μ : Law B} {q t m : ℕ} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

def Decodes (U : Finset (A n)) (x : Fin n) (a : A n) (P : A n → Prop) : Prop :=
  P a ∧ ∀ d ∈ U, P d → d.val x = a.val x

lemma decode_bound {G : Type*} {C : Finset G} (ν : Law C) (P : A n → G → Prop)
    (hn : 1000000 ≤ n)
    (he : ∀ c ∈ U, ∀ d ∈ U, c.val x = d.val x → ∀ g, P c g ↔ P d g)
    (ha : ν.prob (fun g => ¬ P a g) ≤ 11/1000)
    (hd : ∀ d ∈ U, a.val x ≠ d.val x → ν.prob (P d) ≤ 2/(n:ℝ)^2) :
    ν.prob (fun g => ¬ Decodes U x a (fun d => P d g)) ≤ 1/80 := by
  let Q (y : Fin n) (g : G) := ∃ d ∈ U, d.val x = y ∧ a.val x ≠ y ∧ P d g
  have hq (y) (_ : y ∈ univ) : ν.prob (Q y) ≤ 2/(n:ℝ)^2 := by
    by_cases h : ∃ d ∈ U, d.val x = y ∧ a.val x ≠ y
    · obtain ⟨d,hU,rfl,hy⟩ := h
      refine le_trans (ν.prob_mono ?_) (hd d hU hy)
      rintro g _ ⟨c,hc,e,_,hp⟩
      exact (he _ hc _ hU e _).mp hp
    apply ν.cap
    intro g _
    rw [bit_no (show ¬ Q y g from fun ⟨d,hU,e,hy,_⟩ => h ⟨d,hU,e,hy⟩)]
    positivity
  let bad (g : G) := ∃ d ∈ U, a.val x ≠ d.val x ∧ P d g
  have hb : ν.prob bad ≤ (n:ℝ)*(2/(n:ℝ)^2) := by
    simpa only [card_univ,Fintype.card_fin] using ν.union_bound univ Q
      (P:=bad) (fun _ _ ⟨d,hU,hx,hp⟩ => ⟨_,mem_univ _,d,hU,rfl,hx,hp⟩) hq
  have hc : (n:ℝ)*(2/(n:ℝ)^2) ≤ 1/1000 := by
    have hn' : 1000000 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (by linarith))]
    nlinarith
  refine le_trans (ν.split_le ?_) ((add_le_add ha (hb.trans hc)).trans (by norm_num))
  intro g _ hg
  by_cases ht : P a g
  · right
    by_contra hbad
    exact hg ⟨ht,fun d hU hp => by
      by_contra hneq
      exact hbad ⟨d,hU,Ne.symm hneq,hp⟩⟩
  exact .inl ht

def Decoded (U : Finset (A n)) (w : A n) (m t q : ℕ)
    (a b u : A n) (p : A n × A n) (x : Fin n) :=
  Decodes U x a (fun d => leftTest (segment w x t) q a b u d p) ∧
  Decodes U x b (fun d => rightTest (segment w x t) w m q a b u d p)

theorem Sample.decode (h : Sample μ m t q)
    (hc : ∀ d ∈ U, d*w = w*d) (ha : a ∈ U) (hb : b ∈ U)
    (hu : (fixed u).card = m) (hh : (heavy w 1000000 m).card ≤ m) (hx : t ≤ period w x) :
    (μ.independent μ).prob (fun p => ¬ Decoded U w m t q a b u p x) ≤ 1/40 := by
  let T := segment w x t
  have ht : T.card = t := segment_card hx
  have hl : (μ.independent μ).prob
      (fun p => ¬ Decodes U x a (fun d => leftTest T q a b u d p)) ≤ 1/80 := by
    refine decode_bound _ (leftTest T q a b u) h.sc.large ?_
      ((h.left_true_bound ht hu a b).trans (by norm_num)) ?_
    · intro c hc' d hd' he p
      have e (R : A n) : leftScore T R c = leftScore T R d := by
        apply filter_congr
        intro z hz
        rw [(segment_agree (hc _ hc') (hc _ hd') hz).mpr he]
      unfold leftTest
      rw [e]
    intro d hd' he
    exact h.left_false_bound ht
      (fun _ hz => mt (segment_agree (hc _ ha) (hc _ hd') hz).mp he) _ _
  have hr : (μ.independent μ).prob
      (fun p => ¬ Decodes U x b (fun d => rightTest T w m q a b u d p)) ≤ 1/80 := by
    refine decode_bound _ (rightTest T w m q a b u) h.sc.large ?_
      (h.right_true_bound ht hu hh (hc _ ha) b) ?_
    · intro c hc' d hd' he p
      have e (Z V : A n) : rightScore T w m Z V c = rightScore T w m Z V d := by
        apply filter_congr
        intro z hz
        rw [(segment_agree (hc _ hc') (hc _ hd') hz).mpr he]
      unfold rightTest
      rw [e]
    intro d hd' he
    exact h.right_false_bound ht (hc _ ha)
      (fun _ hz => mt (segment_agree (hc _ hb) (hc _ hd') hz).mp he) _
  refine le_trans ((μ.independent μ).split_le ?_) ((add_le_add hl hr).trans (by norm_num))
  exact fun _ _ hbad => not_and_or.mp hbad

lemma Decoded.right_eq {a' b' u' : A n}
    (h : Decoded U w m t q a b u (W,V) x)
    (h' : Decoded U w m t q a' b' u' (W,V) x)
    (hb' : b' ∈ U) (he : word a b u W V = word a' b' u' W V) :
    b.val x = b'.val x := by
  symm
  apply h.2.2 _ hb'
  change 6*q ≤ (rightScore _ _ _ (word a b u W V) _ _).card
  rw [he]
  exact h'.2.1

lemma Decoded.left_eq {a' u' : A n}
    (h : Decoded U w m t q a b u (W,V) x)
    (h' : Decoded U w m t q a' b u' (W,V) x)
    (ha' : a' ∈ U) (he : word a b u W V = word a' b u' W V) :
    a.val x = a'.val x := by
  symm
  apply h.1.2 _ ha'
  change 6*q ≤ (leftScore _ (readLeft (word a b u W V) _) _).card
  rw [he]
  exact h'.1.1

end Babai.Alt
end

noncomputable section -- Babai.Coding
/-! A finite decoding inequality with an explicit exceptional set. -/

open Real
namespace Babai
universe u v w
variable {G : Type u} {H : Type v} {I : Type w}
  {B : Finset G} {C : Finset H} {r s : ℝ}

open Finset
namespace Law
variable (μ : Law B)

theorem many_good {D : Finset I} (X : Finset I) (hD : D ⊆ X)
    (hsmall : 100*D.card ≤ X.card) (hx : 0 < X.card) (P : I → G → Prop)
    [∀ g, DecidablePred fun i => ¬ P i g]
    (hp : ∀ i ∈ X, i ∉ D → μ.prob (fun g => ¬ P i g) ≤ 1/40) :
    1/2 ≤ μ.prob (fun g => 4*(X.filter fun i => ¬ P i g).card ≤ X.card) := by
  classical
  let P' (i : I) g := ¬ P i g
  have hb (i) (hi : i ∈ X) : μ.prob (P' i) ≤ 1/40 + bit (i ∈ D) := by
    by_cases hd : i ∈ D
    · rw [bit_yes hd];exact (μ.prob_le_one _).trans (by norm_num)
    rw [bit_no hd,add_zero]
    exact hp i hi hd
  have ha : μ.mean (fun g => ((X.filter fun i => ¬ P i g).card:ℝ)) ≤
      (X.card:ℝ)*(1/40) + D.card := by
    rw [μ.mean_count X P']
    apply le_trans (sum_le_sum hb)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,bit_sum]
    have he : X.filter (fun i => i ∈ D) = D := by
      ext i
      exact mem_filter.trans ⟨And.right,fun h => ⟨hD h,h⟩⟩
    rw [he]
  have hn : 0 < (X.card:ℝ) := by positivity
  let Q := fun g => 4*(X.filter fun i => ¬ P i g).card ≤ X.card
  have hf : ((X.card:ℝ)/4) * μ.prob (fun g => ¬ Q g) ≤ (X.card:ℝ)*(1/40) + D.card := by
    refine le_trans (μ.markov (fun _ _ => by positivity) ?_) ha
    intro g _ hg
    have hh : (X.card:ℝ) < 4*((X.filter fun i => ¬ P i g).card:ℝ) := by
      exact_mod_cast lt_of_not_ge hg
    linarith
  rw [μ.complement] at hf
  have hsmall' : 100*(D.card:ℝ) ≤ X.card := by exact_mod_cast hsmall
  change 1/2 ≤ μ.prob Q
  nlinarith

theorem coding (X : Finset I) (Y : Finset H) (E : G → I → H) (good : I → G → Prop)
    (hp : ∀ i ∈ X, 1/2 ≤ μ.prob (good i))
    (hm : ∀ g ∈ B, ∀ i ∈ X, E g i ∈ Y)
    (hi : ∀ g ∈ B, ∀ i ∈ X, ∀ j ∈ X, good i g → good j g → E g i = E g j → i = j) :
    X.card ≤ 2*Y.card := by
  classical
  have hlow : (X.card:ℝ)*(1/2) ≤ μ.mean (fun g => ((X.filter fun i => good i g).card:ℝ)) := by
    rw [μ.mean_count X good]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hp
  have hu : μ.mean (fun g => ((X.filter fun i => good i g).card:ℝ)) ≤ Y.card := by
    apply μ.cap
    intro g hg
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (E g) ?_ ?_
    · intro i hi'
      exact hm _ hg i (mem_filter.mp hi').1
    intro i hix j hjx
    exact hi g hg i (mem_filter.mp hix).1 j (mem_filter.mp hjx).1
      (mem_filter.mp hix).2 (mem_filter.mp hjx).2
  have hb : (X.card:ℝ) ≤ 2*Y.card := by linarith
  exact_mod_cast hb

end Law
end Babai
end

noncomputable section -- Babai.Recovery
/-! Encoding a centraliser pair and a conjugate. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

open Finset
variable {B U : Finset (A n)} {μ : Law B} {q t m : ℕ} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

open Classical in
def misses (U : Finset (A n)) (w : A n) (m t q : ℕ)
    (a b u : A n) (p : A n × A n) :=
  univ.filter fun x => ¬ Decoded U w m t q a b u p x

def Good (U : Finset (A n)) (w : A n) (m t q : ℕ)
    (a b u : A n) (p : A n × A n) : Prop :=
  4*(misses U w m t q a b u p).card ≤ n

theorem Sample.good (h : Sample μ m t q)
    (hc : ∀ d ∈ U, d*w = w*d) (ha : a ∈ U) (hb : b ∈ U)
    (hu : (fixed u).card = m) (hh : (heavy w 1000000 m).card ≤ m)
    (hs : 100*(shortCycles w t).card ≤ n) :
    1/2 ≤ (μ.independent μ).prob (Good U w m t q a b u) := by
  classical
  have ht (x : Fin n) (_ : x ∈ univ) (hx : x ∉ shortCycles w t) :
      (μ.independent μ).prob (fun p => ¬ Decoded U w m t q a b u p x) ≤ 1/40 := by
    simp only [shortCycles,mem_filter,mem_univ,true_and,not_lt] at hx
    exact h.decode hc ha hb hu hh hx
  have he := (μ.independent μ).many_good (univ : Finset (Fin n)) (subset_univ (shortCycles w t))
    (by simpa) (by simpa using h.sc.n_pos) (fun x p => Decoded U w m t q a b u p x) ht
  rw [card_univ,Fintype.card_fin] at he
  exact he

lemma Isolated.agree {D E : Finset (Fin n)} (h : Isolated S (12*r))
    (hr : 0 ≤ r) (ha : a ∈ ball S (6*r)) (hb : b ∈ ball S (6*r))
    (hd : 4*D.card ≤ n) (he : 4*E.card ≤ n)
    (hf : ∀ x, x ∉ D → x ∉ E → a.val x = b.val x) : a = b := by
  by_contra hne
  have hl : b⁻¹*a ∈ ball S (12*r) := by
    rw [show 12*r = 6*r+6*r by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv hb) ha
  have hc := h _ hl (fun e => hne (inv_mul_eq_one.mp e).symm)
  have hu : moved (b⁻¹*a) ⊆ D ∪ E := by
    intro x hx
    by_contra hh
    rw [mem_union] at hh
    have he' := hf x (mt Or.inl hh) (mt Or.inr hh)
    exact (mem_support.mp hx) (b.val.symm_apply_eq.mpr he')
  have hm := (card_le_card hu).trans (card_union_le _ _)
  have := fixed_count (b⁻¹*a)
  omega

theorem recover {a' b' u' : A n} (hiso : Isolated S (12*r)) (hr : 0 ≤ r)
    (hc : U ⊆ ball S (6*r))
    (ha : a ∈ U) (hb : b ∈ U) (ha' : a' ∈ U) (hb' : b' ∈ U)
    (h : Good U w m t q a b u (W,V)) (h' : Good U w m t q a' b' u' (W,V))
    (he : word a b u W V = word a' b' u' W V) :
    (a,b,u) = (a',b',u') := by
  classical
  have dec {a b u : A n} {x : Fin n} (hx : x ∉ misses U w m t q a b u (W,V)) :
      Decoded U w m t q a b u (W,V) x := by
    simpa [misses] using hx
  unfold Good at h h'
  have eb := hiso.agree hr (hc hb) (hc hb') h h'
    (fun _ hx hx' => (dec hx).right_eq (dec hx') hb' he)
  subst b'
  have ea := hiso.agree hr (hc ha) (hc ha') h h'
    (fun _ hx hx' => (dec hx).left_eq (dec hx') ha' he)
  subst a'
  have eu : u = u' := mul_left_cancel (mul_right_cancel (mul_left_cancel he))
  rw [eu]

lemma word_length (hr : 0 ≤ r) (ha : a ∈ ball S (6*r)) (hb : b ∈ ball S (6*r))
    (hu : u ∈ ball S (3*r)) (hW : W ∈ ball S r) (hV : V ∈ ball S r) :
    word a b u W V ∈ ball S (18*r) := by
  rw [show 18*r = 6*r+(r+6*r)+(3*r+2*r) by ring]
  exact mem_ball_mul (by positivity) (by positivity)
    (mem_ball_mul (by positivity) (by positivity) ha (mem_ball_mul hr (by positivity) hV hb))
    (conjugate_length (by positivity) hr hu hW)

theorem Sample.encode {F : Finset (A n)}
    (h : Sample μ m t q) (hB : B ⊆ ball S r) (hiso : Isolated S (12*r)) (hr : 0 ≤ r)
    (hU : U ⊆ ball S (6*r)) (hc : ∀ d ∈ U, d*w = w*d)
    (hF : F ⊆ ball S (3*r)) (hf : ∀ u ∈ F, (fixed u).card = m)
    (hh : (heavy w 1000000 m).card ≤ m) (hs : 100*(shortCycles w t).card ≤ n) :
    U.card * (U.card * F.card) ≤ 2*(ball S (18*r)).card := by
  let X := U ×ˢ U ×ˢ F
  let E (p : A n × A n) (d : A n × A n × A n) := word d.1 d.2.1 d.2.2 p.1 p.2
  let G (d : A n × A n × A n) := Good U w m t q d.1 d.2.1 d.2.2
  rw [← card_product,← card_product]
  refine (μ.independent μ).coding X _ E G ?_ ?_ ?_
  · rintro ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx
    exact h.good hc hx.1 hx.2.1 (hf u hx.2.2) hh hs
  · rintro ⟨W,V⟩ hp ⟨a,b,u⟩ hx
    simp only [X,mem_product] at hx hp
    exact word_length hr (hU hx.1) (hU hx.2.1) (hF hx.2.2) (hB hp.1) (hB hp.2)
  rintro ⟨W,V⟩ _ ⟨a,b,u⟩ hx ⟨a',b',u'⟩ hy
  simp only [X,mem_product] at hx hy
  exact recover hiso hr hU hx.1 hx.2.1 hy.1 hy.2.1

end Babai.Alt
end

noncomputable section -- Babai.Thin
/-! The centraliser bound by recovery of two short centraliser elements. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

open Finset
variable {B U : Finset (A n)} {μ : Law B} {q t m : ℕ} {T : Finset (Fin n)}
  {a b c d V W Z : A n}

variable {N : ℕ}

def conjugates (S : Finset (A n)) (r : ℝ) (a : A n) :=
  (ball S r).image (signal a)

lemma conjugates_card (S : Finset (A n)) (hr : 0 ≤ r) (a : A n) :
    (ball S r).card ≤ (commuters S (6*r) a).card * (conjugates S r a).card := by
  refine card_le_mul_card_image _ _ ?_
  intro v hv
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  refine card_le_card_of_injOn (fun c => c⁻¹*b) ?_
    (fun _ _ _ _ e => inv_injective (mul_right_cancel e))
  intro c hc
  obtain ⟨hc,he⟩ := mem_filter.mp hc
  have he' : (c⁻¹)⁻¹*a*c⁻¹ = (b⁻¹)⁻¹*a*b⁻¹ := by rw [inv_inv,inv_inv];exact he
  have h := commute_of_same_conjugate he'
  rw [inv_inv] at h
  exact mem_commuters.mpr ⟨ball_mono (by linarith) (mem_ball_mul hr hr (mem_ball_inv hc) hb),h⟩

lemma fixed_conjugate (v a : A n) : (fixed (signal a v)).card = (fixed a).card := by
  have hf := fixed_count (v*a*v⁻¹)
  rw [moved_conj,card_map] at hf
  unfold signal
  have ha := fixed_count a
  omega

lemma Level.sample (h : Level S r k) (sc : Scales n m t q) (hk : 2*q ≤ k) :
    ∃ μ : Law (ball S r), Sample μ m t q := by
  obtain ⟨hkn,μ,hμ⟩ := h
  have hn := sc.n_pos
  have hq := sc.q_pos
  have he : precision n k ≤ (n:ℝ)⁻¹ :=
    inv_anti₀ (by positivity)
      (le_self_pow₀ (Nat.one_le_cast.mpr hn) (by omega : 10*k ≠ 0))
  exact ⟨μ,sc,(spread_of_mix (hμ.weaken he) hkn).mono hk⟩

theorem Family.thin (f : Family w N m) (hB : ShortPowers S r w N)
    (hr : 0 ≤ r) (hiso : Isolated S (14*r))
    (hcap : n^1000000 ≤ N) (hs : 100*(shortCycles w t).card ≤ n)
    (h : Sample μ m t q) (hμ : B ⊆ ball S r) :
    ThinCentralizer S w r := by
  obtain ⟨j,hj,hj',he⟩ := f.witness
  let U := commuters S (6*r) w
  let F := conjugates S r (w^j)
  have hU : U ⊆ ball S (6*r) := fun _ ha => (mem_commuters.mp ha).1
  have hc : ∀ d ∈ U, d*w = w*d := fun _ ha => (mem_commuters.mp ha).2
  have hF : F ⊆ ball S (3*r) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [show 3*r = r+2*r by ring]
    exact conjugate_length hr hr (hB _ hj hj') hv
  have hf : ∀ u ∈ F, (fixed u).card = m := by
    intro u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hu
    exact (fixed_conjugate v _).trans he
  have hh := f.few_heavy h.sc.n_pos (by decide : 0 < 1000000) hcap
  have hmul := h.encode hμ (hiso.mono (by linarith)) hr hU hc hF hf hh hs
  have ht := conjugates_card S hr (w^j)
  rw [f.sparse.commuters_eq hiso hr hB hj hj'] at ht
  exact (Nat.mul_le_mul_left U.card ht).trans hmul

end Babai.Alt
end

noncomputable section -- Babai.Scales
/-! Numerical choices for the centraliser sampling argument.
All exponents and thresholds are independent of the generators. -/

open Real Vtlean.NonVN
namespace Babai.Alt
variable {n j k : ℕ} {S : Finset (A n)} {r s : ℝ}
open Equiv Equiv.Perm
variable {w u v : A n} {x y z : Fin n}

variable {m N t q K : ℕ}

def Separated (S : Finset (A n)) (r : ℝ) : Prop :=
  ∀ g ∈ ball S r, g ≠ 1 → ((fixed g).card:ℝ) < (n:ℝ)^(99/100:ℝ)

lemma Separated.mono (h : Separated S r) (hs : s ≤ r) :
    Separated S s := fun _ hg => h _ (ball_mono hs hg)

lemma rare_bound (hn : 0 < n) (hL : 10^8 ≤ log (n:ℝ))
    (hm : (m:ℝ) ≤ (n:ℝ)^(99/100:ℝ)) : 10000*m ≤ n := by
  have np : (0:ℝ) < n := by positivity
  have h : (10000:ℝ) ≤ (n:ℝ)^(1/100:ℝ) := by
    rw [Real.rpow_def_of_pos np]
    exact le_trans (by linarith) (add_one_le_exp _)
  have ha := mul_le_mul h hm (Nat.cast_nonneg _) (by positivity)
  rw [← Real.rpow_add np,show (1/100:ℝ)+99/100 = 1 by norm_num,rpow_one] at ha
  exact_mod_cast ha

lemma Separated.isolated (h : Separated S r) (hn : 0 < n)
    (hL : 10^8 ≤ log (n:ℝ)) : Isolated S r := by
  intro g hg ne
  have := rare_bound hn hL (h g hg ne).le
  omega

lemma mask_time (hn : 0 < n) (hq : 1 ≤ q) (hm : 101*q ≤ m) (hm' : m ≤ n)
    (hmax : (m:ℝ) ≤ (n:ℝ)^(99/100:ℝ)) :
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ n ∧ 100*q*n ≤ t*m ∧ t*m ≤ 101*q*n ∧
      log (n:ℝ)/100 ≤ log (t:ℝ) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have np : (0:ℝ) < n := by positivity
  let a := (100:ℝ)*q*n/m
  have ap : 0 ≤ a := by unfold a; positivity
  have lo : 100*q*n ≤ ⌈a⌉₊*m := by
    have he := (div_le_iff₀ mp).mp (show (100:ℝ)*q*n/m ≤ ⌈a⌉₊ from Nat.le_ceil a)
    exact_mod_cast he
  have up : ⌈a⌉₊*m ≤ 101*q*n := by
    have b := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one ap).le mp.le
    rw [add_mul,one_mul,show a * m = (100:ℝ)*q*n by exact div_mul_cancel₀ _ mp.ne'] at b
    have c : (m:ℝ) ≤ (q:ℝ)*n := by
      exact_mod_cast hm'.trans (Nat.le_mul_of_pos_left n hq)
    have d : (⌈a⌉₊:ℝ)*m ≤ 101*(q:ℝ)*n := by linarith
    exact_mod_cast d
  have two : 2 ≤ ⌈a⌉₊ := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
    exact (Nat.mul_le_mul (by omega : 2 ≤ 100*q) hm').trans lo
  have tn : ⌈a⌉₊ ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
    exact up.trans (by rw [mul_comm n];exact Nat.mul_le_mul_right _ hm)
  refine ⟨_,two,tn,lo,up,?_⟩
  have ne : (0:ℝ) < ⌈a⌉₊ := by exact_mod_cast (show 0 < ⌈a⌉₊ by omega)
  have le : (n:ℝ) ≤ (⌈a⌉₊:ℝ)*m := by
    exact_mod_cast (Nat.le_mul_of_pos_left n (by omega : 0 < 100*q)).trans lo
  have hl := log_le_log np le
  have h := log_le_log mp hmax
  rw [log_mul ne.ne' mp.ne'] at hl
  rw [log_rpow np] at h
  linarith

lemma mask_scales (hn : 0 < n) (hL : 10^8 ≤ log (n:ℝ))
    (hm : √(n:ℝ) ≤ (m:ℝ)) (hmax : (m:ℝ) ≤ (n:ℝ)^(99/100:ℝ)) :
    ∃ t q, Scales n m t q ∧ 2 ≤ t ∧ t ≤ n ∧ 2*q ≤ start n ∧
      log (n:ℝ)/100 ≤ log (t:ℝ) ∧ (q:ℝ) ≤ 2*log (n:ℝ) := by
  let q := ⌈log (n:ℝ)⌉₊
  have np : (0:ℝ) < n := by positivity
  have lp : 0 ≤ log (n:ℝ) := by linarith
  have lo : log (n:ℝ) ≤ q := Nat.le_ceil _
  have uq : (q:ℝ) ≤ 2*log (n:ℝ) := by
    have h : (q:ℝ) < log (n:ℝ) + 1 := Nat.ceil_lt_add_one lp
    linarith
  have lq : 100000 ≤ q := by
    exact_mod_cast (show (100000:ℝ) ≤ q by linarith)
  have mn : 10000*m ≤ n := rare_bound hn hL hmax
  have hq : 101*q ≤ m := by
    have a := pow_le_pow_left₀ (by positivity : 0 ≤ log (n:ℝ)/4+1)
      (add_one_le_exp _) 2
    rw [sq (exp _),← exp_add,show log (n:ℝ)/4 + log (n:ℝ)/4 =
      log (n:ℝ)*(1/2) by ring,← Real.rpow_def_of_pos np,← Real.sqrt_eq_rpow] at a
    have cap : (101:ℝ)*q ≤ m := by
      nlinarith only [a,hm,uq,mul_le_mul_of_nonneg_right hL lp,lp]
    exact_mod_cast cap
  have hs : 2*q ≤ start n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_trans _ (Nat.le_ceil _)
    have hh := mul_le_mul_of_nonneg_right hL lp
    nlinarith only [uq,lp,hh,pow_le_pow_right₀
      (by linarith : 1 ≤ log (n:ℝ)) (by decide : (2:ℕ) ≤ 4)]
  obtain ⟨t,t1,t2,tm,tm',lg⟩ := mask_time hn (by omega : 1 ≤ q) hq (by omega) hmax
  exact ⟨t,q,⟨by omega,by omega,mn,lq,by omega,lo,tm,tm'⟩,t1,t2,hs,lg,uq⟩

end Babai.Alt
end
