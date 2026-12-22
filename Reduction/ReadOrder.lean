import Reduction.Compression
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators

/-! Section 5. The cycles of prime-power length needed at the intermediate
level fit into 25(log n)^2 / log log n positions. The target n² refers
to the original degree, even when we prescribe the cycles on a smaller orbit. -/

noncomputable section
open Real Finset Vtlean.NonVN Equiv
namespace Babai.Alt.Reading

namespace Order
variable {n m k v p a : ℕ} {B : Finset ℕ}

def primes (v : ℕ) := (range (v + 1)).filter Nat.Prime
def len (v p : ℕ) := p ^ Nat.log p v

lemma info (hp : p ∈ primes v) : p.Prime ∧ p ≤ v :=
  ⟨(mem_filter.mp hp).2, Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)⟩

lemma positive (hp : p ∈ primes v) : 0 < len v p :=
  pow_pos (info hp).1.pos _

lemma long (hp : p ∈ primes v) : v ≤ (len v p)^2 := by
  obtain ⟨h,b⟩ := info hp
  have t := Nat.log_pos h.one_lt b
  unfold len
  rw [← pow_mul]
  exact (Nat.lt_pow_succ_log_self h.one_lt v).le.trans
    (Nat.pow_le_pow_right h.pos (by omega))

/-- Every length up to v divides the product of the maximal prime powers. -/
lemma divides (h : 0 < a) (ha : a ≤ v) : a ∣ ∏ p ∈ primes v, len v p := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p i hp hi
  by_cases iz : i = 0
  · simp [iz]
  have bound := (Nat.le_of_dvd h hi).trans ha
  have ple : p ≤ v := (Nat.le_of_dvd (pow_pos hp.pos i) (dvd_pow_self p iz)).trans bound
  have mem : p ∈ primes v := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ple), hp⟩
  exact (pow_dvd_pow p (Nat.le_log_of_pow_le hp.one_lt bound)).trans
    (dvd_prod_of_mem (len v) mem)

/-- The binomial lower bound on the common multiple. -/
lemma binomial (hv : 0 < v) : 2^v ≤ (v+1) * ∏ p ∈ primes v, len v p := by
  have pos : 0 < ∏ p ∈ primes v, len v p := prod_pos fun _ hp => positive hp
  rw [← Nat.sum_range_choose]
  refine (sum_le_sum (s := range (v+1)) (g := fun _ => ∏ p ∈ primes v, len v p)
    (fun i hi => Nat.le_of_dvd pos (choose_multiple hv (fun _ => divides)
      (Nat.lt_succ_iff.mp (mem_range.mp hi))))).trans ?_
  simp [sum_const, smul_eq_mul]

lemma numeric (hn : 1 ≤ n) (hL : 100 ≤ log (n : ℝ))
    (lo : 4*log (n : ℝ) ≤ v) (hi : (v : ℝ) < 4*log (n : ℝ)+1) :
    (v+1)*n^2 < 2^v := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have lp : 0 < log (n : ℝ) := by linarith only [hL]
  have l2 : 3/5 ≤ log 2 := by
    have a := log_le_log (by positivity) (show (3:ℝ)^3 ≤ 2^5 by norm_num)
    rw [log_pow, log_pow] at a
    push_cast at a
    linarith only [a, log_three]
  have small : log ((v : ℝ)+1) ≤ log (n : ℝ)/3 := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    have a := pow_div_factorial_le_exp (log (n : ℝ)/3) (by positivity) 2
    norm_num [Nat.factorial] at a
    linarith only [a, hi, hL, mul_le_mul_of_nonneg_right hL lp.le]
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ← log_lt_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow]
  push_cast
  linarith only [small, lo, lp, mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) v)]

/-- Delete redundant powers. Deleting just one more would drop the product
below the required threshold, and each retained length is at least √v. -/
lemma select (hn : 1 ≤ n) (hv : 0 < v) (high : (v+1)*n^2 < 2^v) :
    ∃ B : Finset ℕ, B.Nonempty ∧ B ⊆ primes v ∧ n^2 < ∏ p ∈ B, len v p ∧
      ∃ p ∈ B, v^(B.erase p).card ≤ (n^2)^2 := by
  let F := (primes v).powerset.filter fun s => n^2 < ∏ p ∈ s, len v p
  have ok : primes v ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    lt_of_mul_lt_mul_left (high.trans_le (binomial hv)) (Nat.zero_le _)⟩
  obtain ⟨B,hB,minimal⟩ := exists_min_image F Finset.card ⟨_,ok⟩
  obtain ⟨sub,big⟩ := mem_filter.mp hB
  have sub' := mem_powerset.mp sub
  have ne : B.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, prod_empty] at big
    exact big.not_ge (one_le_pow₀ hn)
  obtain ⟨p,hp⟩ := ne
  refine ⟨B,⟨p,hp⟩,sub',big,p,hp,?_⟩
  have b : ∏ q ∈ B.erase p, len v q ≤ n^2 := by
    by_contra! h
    exact (card_erase_lt_of_mem hp).not_ge (minimal _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub'), h⟩))
  have a := Finset.prod_le_prod' (s := B.erase p) (f := fun _ => v)
    (g := fun q => (len v q)^2) (fun q hq => long (sub' (mem_of_mem_erase hq)))
  rw [prod_const, prod_pow] at a
  exact a.trans (Nat.pow_le_pow_left b 2)

lemma fit (hn : 1 ≤ n) (hL : 100 ≤ log (n : ℝ))
    (lo : 4*log (n : ℝ) ≤ v) (hi : (v : ℝ) < 4*log (n : ℝ)+1)
    (hp : p ∈ B) (h : v^(B.erase p).card ≤ (n^2)^2) :
    B.card * v < ⌈25 * log (n : ℝ)^2 / log (log (n : ℝ))⌉₊ := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have lp : 1 < log (n : ℝ) := by linarith only [hL]
  have vp : 0 < (v : ℝ) := by linarith only [lo,lp]
  have a : (v : ℝ)^(B.erase p).card ≤ ((n : ℝ)^2)^2 := by exact_mod_cast h
  have z := log_le_log (by positivity) a
  rw [log_pow, log_pow, log_pow] at z
  push_cast at z
  have q := log_le_log (zero_lt_one.trans lp) (by linarith only [lp,lo] : log (n : ℝ) ≤ v)
  have cc : ((B.erase p).card : ℝ) + 1 = B.card := by exact_mod_cast card_erase_add_one hp
  have bc : (B.card : ℝ) * log (log (n : ℝ)) < 5 * log (n : ℝ) := by
    rw [← cc]
    linarith only [z, log_le_sub_one_of_pos (zero_lt_one.trans lp),
      mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) (B.erase p).card)]
  apply (Nat.cast_lt (α:=ℝ)).mp
  refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
  rw [Nat.cast_mul]
  apply (lt_div_iff₀ (log_pos lp)).mpr
  linarith only [mul_lt_mul_of_pos_right bc vp, mul_le_mul_of_nonneg_left
    (by linarith only [hi,lp] : (v : ℝ) ≤ 5*log (n : ℝ)) (zero_lt_one.trans lp).le]

/-- Coprimality converts all the individual divisibilities into one. -/
lemma powers_dvd (sub : B ⊆ primes v) (h : ∀ p ∈ B, len v p ∣ a) :
    (∏ p ∈ B, len v p) ∣ a := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    rw [prod_insert hp]
    have cop : (len v p).Coprime (∏ q ∈ B, len v q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.coprime_pow_primes _ _ (info (sub (mem_insert_self _ _))).1
        (info (sub (mem_insert_of_mem hq))).1 (fun e => hp (e.symm ▸ hq))
    exact cop.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self _ _))
      (ih (fun _ hm => sub (mem_insert_of_mem hm)) (fun _ hm => h _ (mem_insert_of_mem hm)))

abbrev Positions (v : ℕ) (B : Finset ℕ) := Σ p : ↥B, Fin ((len v p.val).pred + 1)

def spin (v : ℕ) (B : Finset ℕ) : Perm (Positions v B) :=
  Equiv.sigmaCongrRight fun p : ↥B => Equiv.addRight (1 : Fin ((len v p.val).pred + 1))

lemma count (hv : 0 < v) (sub : B ⊆ primes v) :
    Fintype.card (Positions v B) ≤ B.card * v := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h (p : ↥B) (_ : p ∈ (univ : Finset ↥B)) : (len v p.val).pred + 1 ≤ v := by
    change (len v p.val).pred.succ ≤ v
    rw [Nat.succ_pred_eq_of_pos (positive (sub p.property))]
    exact Nat.pow_log_le_self _ hv.ne'
  simpa only [card_univ, Fintype.card_coe, smul_eq_mul] using
    (sum_le_card_nsmul univ (fun p : ↥B => (len v p.val).pred + 1) v h)

open scoped Fin.NatCast in
lemma forced (sub : B ⊆ primes v) {w : Perm (Fin m)} {e : Positions v B ↪ Fin m}
    (act : ∀ x, w (e x) = e (spin v B x)) (ha : w^a = 1) :
    (∏ p ∈ B, len v p) ∣ a := by
  apply powers_dvd sub
  intro p hp
  let i : ↥B := ⟨p,hp⟩
  have hw (j : ℕ) : (w^j) (e ⟨i,0⟩) = e ⟨i,Nat.cast j⟩ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, ih, act, Nat.cast_succ]
      rfl
  have hz := hw a
  rw [ha] at hz
  have eq : (Nat.cast a : Fin ((len v i.val).pred+1)) = 0 :=
    eq_of_heq (Sigma.mk.inj (e.injective hz.symm)).2
  have res := Fin.natCast_eq_zero.mp eq
  change (len v p).pred.succ ∣ a at res
  rwa [Nat.succ_pred_eq_of_pos (positive (sub hp))] at res

end Order

open Babai.Alt.Reading.Order

/-- A single prescription at the intermediate level, independent of the ambient degree. -/
theorem order_prescription {n k : ℕ} (hn : 1 ≤ n) (hL : 100 ≤ log (n : ℝ))
    (hk : ⌈25 * log (n : ℝ)^2 / log (log (n : ℝ))⌉₊ ≤ k) :
    ∃ (X : Type) (ft : Fintype X) (_ : Nonempty X), @Fintype.card X ft ≤ k ∧
      ∃ f : Perm X, ∀ {m a : ℕ} {w : Perm (Fin m)} {e : X ↪ Fin m},
        (∀ x, w (e x) = e (f x)) → 0 < a → w^a = 1 → n^2 < a := by
  let v := ⌈4 * log (n : ℝ)⌉₊
  have lo : 4*log (n : ℝ) ≤ v := Nat.le_ceil _
  have hi : (v : ℝ) < 4*log (n : ℝ)+1 := Nat.ceil_lt_add_one (by linarith)
  have hv : 0 < v := Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [lo,hL])
  obtain ⟨B,ne,sub,big,p,hp,lim⟩ := Order.select hn hv (numeric hn hL lo hi)
  exact ⟨Positions v B,inferInstance,⟨⟨⟨p,hp⟩,0⟩⟩,
    (Order.count hv sub).trans ((fit hn hL lo hi hp lim).le.trans hk), spin v B,
    fun act pos idn => big.trans_le (Nat.le_of_dvd pos (forced sub act idn))⟩

theorem order_from_level {n m k : ℕ} {S : Finset (A m)} {r : ℝ}
    (hn : 1 ≤ n) (hL : 100 ≤ log (n : ℝ))
    (hk : ⌈25 * log (n : ℝ)^2 / log (log (n : ℝ))⌉₊ ≤ k)
    (l : Level S r k) : ∃ w ∈ ball S r, n^2 < orderOf w := by
  obtain ⟨X,ft,ne,cap,f,big⟩ := order_prescription hn hL hk
  obtain ⟨w,hw,e,act⟩ := l.realise cap f
  exact ⟨w,hw,big act (orderOf_pos w) (by rw [← Subgroup.coe_pow, pow_orderOf_eq_one]; rfl)⟩

theorem order_from_transport {n m k : ℕ} {S : Finset (Perm (Fin m))} {r : ℝ}
    (hn : 1 ≤ n) (hL : 100 ≤ log (n : ℝ))
    (hk : ⌈25 * log (n : ℝ)^2 / log (log (n : ℝ))⌉₊ ≤ k)
    (hkm : k ≤ m)
    (l : ∀ j, 1 ≤ j → j ≤ k → ∀ x y : Tuples m j, ∃ g ∈ ball S r, g • x = y) :
    ∃ w ∈ ball S r, n^2 < orderOf w := by
  obtain ⟨X,ft,ne,cap,f,big⟩ := order_prescription hn hL hk
  let d := Fintype.equivFin X
  let e := d.toEmbedding.trans (Fin.castLEEmb (cap.trans hkm))
  let x := d.symm.toEmbedding.trans e
  let y := d.symm.toEmbedding.trans (f.toEmbedding.trans e)
  obtain ⟨w,hw,he⟩ := l _ Fintype.card_pos cap x y
  have act (z : X) : w (e z) = e (f z) := by
    have eq := congrArg (fun t : Tuples m (Fintype.card X) => t (d z)) he
    change w (e (d.symm (d z))) = e (f (d.symm (d z))) at eq
    rwa [d.symm_apply_apply] at eq
  exact ⟨w,hw,big act (orderOf_pos w) (pow_orderOf_eq_one w)⟩

end Babai.Alt.Reading

