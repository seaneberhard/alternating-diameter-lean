import Reduction.Groups

/-! Lemma 5.4. Use the initial lcm in (5.3) for the small factors, and
group larger primes by the integer logarithm of their cumulative product.
The index bound (5.4) is primeIndex_le. -/

noncomputable section
open Finset
namespace Babai.Alt.Reading
open Babai.Lengths

variable {H N a u p q : ℕ}

def initialLCM (H : ℕ) := (Ioc 0 H).lcm id

lemma initialLCM_pos (H : ℕ) : 0 < initialLCM H := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr fun _ h => (mem_Ioc.mp h).1.ne'

lemma initialLCM_powers (H : ℕ) : CoversPowers H (initialLCM H) := by
  intro p hp
  by_cases h : H = 0
  · rw [h,Nat.log_of_lt hp.pos]
    exact Nat.zero_le _
  apply (hp.pow_dvd_iff_le_factorization (initialLCM_pos H).ne').mp
  exact Finset.dvd_lcm (f:=id) (mem_Ioc.mpr ⟨pow_pos hp.pos _, Nat.pow_log_le_self p h⟩)

private lemma initial_dvd (hu : 0 < u) (h : CoversPowers H u) : initialLCM H ∣ u := by
  apply Finset.lcm_dvd
  intro a ha
  obtain ⟨pos,le⟩ := mem_Ioc.mp ha
  change a ∣ u
  rw [← Nat.factorization_prime_le_iff_dvd pos.ne' hu.ne']
  intro p hp
  refine le_trans (Nat.le_log_of_pow_le hp.one_lt ?_) (h p hp)
  exact (Nat.le_of_dvd pos ((hp.pow_dvd_iff_le_factorization pos.ne').mpr le_rfl)).trans le

lemma initialLCM_double (ha : 0 < a) :
    initialLCM (a+a) ∣ initialLCM a * (a+a).choose a :=
  initial_dvd (Nat.mul_pos (initialLCM_pos a) (Nat.choose_pos (by omega)))
    (cover_double ha (initialLCM_pos a) (initialLCM_powers a))

lemma initialLCM_le (hH : Scale H) : initialLCM H ≤ 2^(2*H) := by
  obtain ⟨i,rfl⟩ := hH
  induction i with
  | zero =>
    rw [pow_zero]
    apply Nat.le_of_dvd (by decide)
    apply Finset.lcm_dvd
    intro b hb
    obtain ⟨_,_⟩ := mem_Ioc.mp hb
    rw [show b = 1 by omega]
    exact one_dvd _
  | succ i ih =>
    rw [pow_succ,mul_two]
    refine (Nat.le_of_dvd (Nat.mul_pos (initialLCM_pos (2^i)) (Nat.choose_pos (Nat.le_add_right (2^i) (2^i))))
      (initialLCM_double (show 0 < 2^i by positivity))).trans ?_
    rw [mul_add,pow_add]
    exact Nat.mul_le_mul ih (by rw [two_mul (2^i)]; exact Nat.choose_le_two_pow _ _)

def smallQ (H : ℕ) := initialLCM H ^ 4

theorem smallQ_pos (H : ℕ) : 0 < smallQ H := pow_pos (initialLCM_pos _) _

theorem smallQ_le (hH : Scale H) : smallQ H ≤ 2^(8*H) := by
  refine (Nat.pow_le_pow_left (initialLCM_le hH) 4).trans ?_
  rw [← pow_mul,show 2*H*4 = 8*H by ring]

/-- The exceptional set is Sean's explicit list of singleton candidates.
Outside it the entire smooth factor divides the same fourth power. -/
theorem smallQ_split (H : ℕ) (ha : 0 < a) (hN : a ≤ N) :
    a ∈ exceptions N H ∨ ∃ u v, 0 < u ∧ 0 < v ∧ u ∣ smallQ H ∧ Rough H v ∧ u*v=a := by
  obtain ⟨u,v,hu,hv,hs,hr,e⟩ := smooth_rough H ha
  by_cases hd : u ∣ smallQ H
  · exact Or.inr ⟨u,v,hu,hv,hd,hr,e⟩
  obtain ⟨p,hp,hp',bad⟩ := bad_dvd (initialLCM_powers H) (initialLCM_pos H) hu hs hd
  exact Or.inl (exceptional hp hp' (e ▸ dvd_mul_of_dvd_left bad v) ha hN)

theorem singleton_count (N : ℕ) (hH : 0 < H) : (exceptions N H).card ≤ N/H := by
  rw [Nat.le_div_iff_mul_le hH, mul_comm]
  exact exceptions_size N H

private def primesTo (p : ℕ) := (Ioc 0 p).filter Nat.Prime
private def total (p : ℕ) := ∏ r ∈ primesTo p, r

private lemma total_pos (p : ℕ) : 0 < total p :=
  Finset.prod_pos (f:=fun r => r) fun _ hr => (mem_filter.mp hr).2.pos

private lemma total_mono (h : p ≤ q) : total p ≤ total q := by
  apply Nat.le_of_dvd (total_pos q)
  apply Finset.prod_dvd_prod_of_subset
  intro r hr
  obtain ⟨hi,hp⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans h⟩,hp⟩

private lemma total_le (h : 0 < p) : total p ≤ 2^(4*p) := by
  let b := 2^(Nat.log 2 p + 1)
  have hb : Scale b := ⟨_,rfl⟩
  have lo : p ≤ b := (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) p).le
  have hi : b ≤ 2*p := by
    unfold b
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 h.ne')
  have dv : total p ∣ initialLCM b := by
    refine Finset.prod_primes_dvd _ (fun r hr => (mem_filter.mp hr).2.prime) ?_
    intro r hr
    obtain ⟨pos,le⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    exact Finset.dvd_lcm (f:=id) (mem_Ioc.mpr ⟨pos,le.trans lo⟩)
  exact (Nat.le_of_dvd (initialLCM_pos b) dv).trans
    ((initialLCM_le hb).trans (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Integer logarithms give the same index since the divisor H is integral. -/
def primeIndex (H p : ℕ) := 1 + Nat.log 2 (total p) / H

theorem primeIndex_pos (H p : ℕ) : 0 < primeIndex H p :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)

theorem primeIndex_mono (H : ℕ) (h : p ≤ q) : primeIndex H p ≤ primeIndex H q :=
  Nat.add_le_add_left (Nat.div_le_div_right (Nat.log_mono_right (total_mono h))) 1

theorem primeIndex_le (h : H < p) : H * primeIndex H p ≤ 5*p := by
  have hb := Nat.log_mono_right (b:=2) (total_le (Nat.zero_lt_of_lt h))
  rw [Nat.log_pow (by decide : 1 < (2:ℕ))] at hb
  have hd := Nat.mul_div_le (Nat.log 2 (total p)) H
  rw [primeIndex,mul_add,mul_one]
  omega

private def members (H N i : ℕ) :=
  (Ioc H N).filter (fun r => r.Prime ∧ primeIndex H r = i)

def primeBlock (H N i : ℕ) := ∏ r ∈ members H N i, r

private lemma same_index (hH : 0 < H) (he : primeIndex H q = primeIndex H p) :
    total q < total p * 2^H := by
  have e : Nat.log 2 (total q)/H = Nat.log 2 (total p)/H := Nat.add_left_cancel he
  have hu := Nat.mod_add_div (Nat.log 2 (total q)) H
  rw [e] at hu
  have bound : Nat.log 2 (total q) < Nat.log 2 (total p) + H := by
    have := Nat.mod_lt (Nat.log 2 (total q)) hH
    have := Nat.mul_div_le (Nat.log 2 (total p)) H
    omega
  refine (Nat.lt_pow_of_log_lt (by decide : 1 < (2:ℕ)) bound).trans_le ?_
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (total_pos _).ne')

/-- The product of a block, after omitting its smallest prime, is at
most 2^H. Omitting any other member can only decrease this product. -/
theorem primeBlock_spec (hH : 0 < H) (hp : p.Prime) (hlo : H < p) (hi : p ≤ N) :
    0 < primeBlock H N (primeIndex H p) ∧ p ∣ primeBlock H N (primeIndex H p) ∧
    primeBlock H N (primeIndex H p) ≤ 2^H*p := by
  let T := members H N (primeIndex H p)
  have h : p ∈ T := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hi⟩,hp,rfl⟩
  have ne : T.Nonempty := ⟨p,h⟩
  let a := T.min' ne
  let b := T.max' ne
  have ha : a ∈ T := T.min'_mem ne
  have hb : b ∈ T := T.max'_mem ne
  have low (r) (hr : r ∈ T) : a ≤ r := T.min'_le r hr
  have high (r) (hr : r ∈ T) : r ≤ b := T.le_max' r hr
  have info (r) (hr : r ∈ T) : r.Prime ∧ primeIndex H r = primeIndex H p :=
    (mem_filter.mp hr).2
  refine ⟨Finset.prod_pos (f:=fun r => r) (fun r hr => (info r hr).1.pos),
    dvd_prod_of_mem (fun r => r) h,?_⟩
  have separate : Disjoint (primesTo a) (T.erase a) := by
    refine disjoint_left.mpr fun r hr hr' => ?_
    have le := (mem_Ioc.mp (mem_filter.mp hr).1).2
    exact (mem_erase.mp hr').1 (le.antisymm (low r (mem_erase.mp hr').2))
  have sub : primesTo a ∪ T.erase a ⊆ primesTo b := by
    intro r hr
    rcases mem_union.mp hr with left | right
    · obtain ⟨hi',pr⟩ := mem_filter.mp left
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi').1,
        (mem_Ioc.mp hi').2.trans (high a ha)⟩,pr⟩
    have hr' := (mem_erase.mp right).2
    have pr := (info r hr').1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,high r hr'⟩,pr⟩
  have dv : total a * (∏ r ∈ T.erase a, r) ∣ total b := by
    unfold total
    rw [← prod_union separate]
    exact Finset.prod_dvd_prod_of_subset _ _ _ sub
  have lt := (Nat.le_of_dvd (total_pos b) dv).trans
    (same_index hH ((info b hb).2.trans (info a ha).2.symm)).le
  have bound := Nat.le_of_mul_le_mul_left lt (total_pos a)
  change (∏ r ∈ T, r) ≤ _
  rw [← Finset.prod_erase_mul T (fun r => r) ha]
  exact Nat.mul_le_mul bound (low p h)

end Babai.Alt.Reading
end

