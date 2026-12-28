import Six.NestAssembly

/-!
The simultaneous moment bound for the signed walks of paper.tex lines
908–995. Inputs are counts of meeting starts for distinct sign words,
moments of the candidate counts and a conditional loss bound for each
candidate. Conjugator pairs use one law at every level.
-/

noncomputable section
namespace Six.NestMoments
open Equiv Finset
open Six.NestChain Six.NestKernel Six.NestLoss Six.NestVolume Six.NestSelection

variable {X I : Type*} [Fintype X] [DecidableEq X] [Fintype I]
variable (h : Perm X) (u v : I → Perm X) (z : I → ℝ)
variable {m e j : ℕ} {n r₁ r₂ : ℝ}

/-- Upper bound for the number of discarded single starts. -/
def lost (m j : ℕ) : ℝ := ((2 * (m+1) * 2^j * (short h).card : ℕ) : ℝ)

theorem lost_mono (hj : j ≤ e) : lost h m j ≤ lost h m e :=
  Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) hj)))

/-- The two counts entering the diagram argument. -/
def firstCount (j : ℕ) (a b : Signs m) : ℝ :=
  ∑ i, z i * (meetings (conj h u i) (conj h v i) j a b).card

def secondCount (j : ℕ) (a b : Signs m) : ℝ :=
  ∑ i, z i * (meetings (conj h u i) (conj h v i) j a b).offDiag.card

def firstK (m : ℕ) (i : I) := oneKernel (conj h u i) (conj h v i) (@signs m) weight

def secondK (m : ℕ) (i : I) := twoKernel (conj h u i) (conj h v i) (@signs m) weight

omit [Fintype I] in
theorem discard_mass (i : I) (m j : ℕ) :
    (∑ x, (1 - ∑ y, firstK h u v m i j x y)) ≤ lost h m j := by
  let f := fun a : Signs m => (eval (conj h u i) (conj h v i) (expanded j a) : X → X)
  let D := fun a : Signs m => Retained (conj h u i) (conj h v i) (expanded j a)
  change (∑ x, (1 - ∑ y, kernel weight f D x y)) ≤ _
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, mass _ _ _ (weight_total m),
    sub_sub_cancel]
  have per (a : Signs m) : ((missed D a).card : ℝ) ≤ lost h m j := by
    have hm := (walk_missed h (u i) (v i) j true signs a).1
    rw [signs_length] at hm
    exact Nat.cast_le.mpr hm
  exact (sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (per a) (weight_nonneg a)).trans_eq
    (by rw [← sum_mul,weight_total,one_mul])

theorem first_error (hc : (Fintype.card X : ℝ) = n) (hn : 0 < n)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∑ i, z i = 1)
    (hj : j ≤ e)
    (hr : distinctCost (firstCount (m := m) h u v z j) ≤ 1 + r₁) :
    (∑ i, z i * singleError n (firstK h u v m i j)) ≤
      3 * lost h m e + n * (n / 2^m + r₁) := by
  have hd : (∑ i, z i * ∑ x, (1 - ∑ y, firstK h u v m i j x y)) ≤ lost h m j :=
    (sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (discard_mass h u v i m j) (hz i)).trans_eq
        (by rw [← sum_mul,hz',one_mul])
  have hs := single_hs z h u v j hc hn hz hz' (firstCount (m := m) h u v z j)
    (fun _ _ _ => le_rfl)
  refine (mean_singleError hn (fun i => firstK h u v m i j) hd hs).trans ?_
  change lost h m j + n * (n / 2^m + distinctCost _ - 1 + 2 * (lost h m j / n)) ≤ _
  rw [mul_add, ← mul_assoc n 2, mul_comm n 2, mul_assoc, mul_div_cancel₀ _ hn.ne']
  linarith only [mul_le_mul_of_nonneg_left hr hn.le, lost_mono (m := m) h hj]

theorem second_error (hc : (Fintype.card X : ℝ) = n) (hn : 1 < n)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∑ i, z i = 1)
    (hj : j ≤ e)
    (hr : distinctCost (secondCount (m := m) h u v z j) ≤ 1 + r₂) :
    (∑ i, z i * pairError n (secondK h u v m i j)) ≤
      n * (n - 1) / 2^m + r₂ + 4 * (lost h m e / n) := by
  have hs := pair_hs z h u v j hc hn hz hz' (secondCount (m := m) h u v z j)
    (fun _ _ _ => le_rfl)
  refine hs.trans ?_
  change n * (n - 1) / 2^m + distinctCost _ - 1 + 2 * (2 * lost h m j / n) ≤ _
  rw [mul_div_assoc 2]
  linarith only [hr, div_le_div_of_nonneg_right (lost_mono (m := m) h hj) (zero_le_one.trans hn.le)]



open Real Six.NestAssembly Six.NestExponents Six.NestScales Six.NestTree Six.NestSquare

private theorem scales {k : ℕ} (room : Room n 0.001)
    (hk : 0 < k) (hk' : k ≤ ⌈n ^ (0.0305:ℝ)⌉₊) :
    16 ≤ n ^ (0.005:ℝ) ∧ (turns k : ℝ) + 1 ≤ n ^ (0.005:ℝ) ∧
      (2:ℝ)^turns k ≤ n ^ (0.008:ℝ) := by
  have h0 := zero_lt_one.trans_le room.one
  have h5 := rpow_le_rpow_of_exponent_le room.one (show (0.001:ℝ) ≤ 0.005 by norm_num)
  have h16 : 16 ≤ n ^ (0.005:ℝ) := by linarith only [room.huge,h5]
  have hlog : log n ≤ n ^ (0.005:ℝ) := by
    nlinarith only [room.absorb,h5,sq_nonneg (log n),log_nonneg room.one]
  have k32 : (k:ℝ) ≤ n ^ (0.032:ℝ) := by
    calc
      (k:ℝ) ≤ n ^ (0.0305:ℝ) + 1 := (Nat.cast_le.mpr hk').trans
        (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ n ^ (0.0305:ℝ) * n ^ (0.001:ℝ) := by
        have h1 := one_le_rpow room.one (show (0:ℝ) ≤ 0.0305 by norm_num)
        linarith only [h1,mul_le_mul_of_nonneg_left room.huge.le (zero_le_one.trans h1)]
      _ ≤ _ := by
        rw [← rpow_add h0]
        exact rpow_le_rpow_of_exponent_le room.one (by norm_num)
  have kn : (k:ℝ) ≤ n := k32.trans
    ((rpow_le_rpow_of_exponent_le room.one (show (0.032:ℝ) ≤ 1 by norm_num)).trans_eq (rpow_one n))
  refine ⟨h16,levels hk kn h16 hlog,?_⟩
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
  rw [← rpow_mul_natCast h0.le, show (0.008:ℝ) * ↑(4:ℕ) = 0.032 by norm_num]
  exact le_trans (by exact_mod_cast turns_cost hk) k32

private theorem diagonal (room : Room n 0.001) (hm : 20 * log n ≤ (m:ℝ) + 1) :
    n^2 / 2^m ≤ n ^ (-0.18:ℝ) / 3 := by
  have h0 := zero_lt_one.trans_le room.one
  have hn : 2 ≤ n := by
    have b := rpow_le_rpow_of_exponent_le room.one (show (0.001:ℝ) ≤ 1 by norm_num)
    rw [rpow_one] at b
    linarith only [b,room.huge]
  have h2 : 1/2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at this ⊢
    linarith
  have h3 : n^3 ≤ (2:ℝ)^m := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    norm_num
    linarith only [hm,h2,log_le_log (by norm_num) hn,
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)]
  have h82 : 3 ≤ n ^ (0.82:ℝ) := by
    linarith only [room.huge,rpow_le_rpow_of_exponent_le room.one
      (show (0.001:ℝ) ≤ 0.82 by norm_num)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ ≤ n^2 * n ^ (0.82:ℝ) := mul_le_mul_of_nonneg_left h82 (sq_nonneg _)
    _ = n ^ (-0.18:ℝ) * n^3 := by
      rw [← rpow_natCast n 2, ← rpow_natCast n 3, ← rpow_add h0, ← rpow_add h0]
      congr 1
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem discarded_at {b c : ℝ} (room : Room n b) (cut : b+c ≤ 0.016)
    (hm : (m:ℝ) + 1 ≤ 20 * log n + 1) (he : (2:ℝ)^e ≤ n ^ (c:ℝ))
    (hs : fixed (h^2) < n ^ (0.804:ℝ)) :
    12 * lost h m e ≤ n * n ^ (-0.18:ℝ) := by
  have h0 := zero_lt_one.trans_le room.one
  have hshort : ((short h).card : ℝ) < n ^ (0.804:ℝ) := by
    simpa [short, fixed, sq, Perm.mul_apply] using hs
  have h24 : 12 * (2 * ((m:ℝ) + 1)) ≤ n ^ (b:ℝ) := by
    nlinarith only [room.absorb, hm, log_nonneg room.one, sq_nonneg (log n)]
  unfold lost
  push_cast
  calc
    _ = (12 * (2 * ((m:ℝ)+1))) * (2:ℝ)^e * (short h).card := by ring
    _ ≤ n ^ (b:ℝ) * n ^ (c:ℝ) * n ^ (0.804:ℝ) :=
      mul_le_mul (mul_le_mul h24 he (by positivity) (by positivity)) hshort.le
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← rpow_add h0, ← rpow_add h0, show n * n ^ (-0.18:ℝ) = n ^ (1 + (-0.18:ℝ)) by
        rw [rpow_add h0, rpow_one]]
      exact rpow_le_rpow_of_exponent_le room.one (by linarith only [cut])


variable (Z : I → ℕ → Finset X)
local notation "N" => (Fintype.card X : ℝ)
local notation "M" => (fixed h ^ 2 / N)

/-- The unresolved finite diagram and candidate estimates. No kernel
norm or joint choice of levels is included as a hypothesis. -/
structure EstimatesAt (m e : ℕ) (β : ℝ) : Prop where
  singles : ∀ j ≤ e, distinctCost (firstCount (m := m) h u v z j) ≤
    1 + N ^ (-0.18:ℝ) / 3
  pairs : ∀ j ≤ e, distinctCost (secondCount (m := m) h u v z j) ≤
    1 + N ^ (-0.18:ℝ) / 3
  mean : ∀ j < e, M - M * N ^ (-β:ℝ) / 4 ≤
    (∑ i, z i * ((Z i j).card : ℝ)) ∧ (∑ i, z i * ((Z i j).card : ℝ)) ≤ 2 * M
  second : ∀ j < e, (∑ i, z i * ((Z i j).card : ℝ)^2) ≤
    M^2 + M^2 * N ^ (-β:ℝ) / 2
  conditional : ∀ j < e, ∀ x,
    (∑ i, if x ∈ Z i j then z i * loss N (firstK h u v m i j x) else 0) ≤
      (N ^ (-0.18:ℝ) / 2) * (∑ i, if x ∈ Z i j then z i else 0)

abbrev Estimates (m k : ℕ) := EstimatesAt h u v z Z m (turns k) 0.03

variable {k : ℕ}

theorem score_at {β : ℝ} (room : Room N 0.001) (hf : 0 < fixed h)
    (h16 : 16 ≤ N ^ (0.005:ℝ)) (he : (e:ℝ)+1 ≤ N ^ (0.005:ℝ))
    (hd : 12 * lost h m e ≤ N * N ^ (-0.18:ℝ))
    (hm : m + 1 = ⌈20 * log N⌉₊)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∑ i, z i = 1) (hb : 0.01 ≤ β)
    (r : EstimatesAt h u v z Z m e β) :
    (∑ i, z i * score N (N ^ (-0.085:ℝ)) (N ^ (-0.08:ℝ)) M e
      (firstK h u v m i) (secondK h u v m i) (Z i)) < 1 := by
  have hn := zero_lt_one.trans_le room.one
  have hn1 : 1 < N := by
    have t := rpow_le_rpow_of_exponent_le room.one (show (0.001:ℝ) ≤ 1 by norm_num)
    rw [rpow_one] at t
    linarith only [t, room.huge]
  have hm0 : 0 < M := by positivity
  have low : 20 * log N ≤ (m:ℝ) + 1 := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one, hm]
    exact Nat.le_ceil _
  have diag := diagonal room low
  have diag₁ : N / 2^m ≤ N ^ (-0.18:ℝ) / 3 :=
    (div_le_div_of_nonneg_right (le_self_pow₀ room.one (by decide : (2:ℕ) ≠ 0))
      (by positivity)).trans diag
  have diag₂ : N * (N - 1) / 2^m ≤ N ^ (-0.18:ℝ) / 3 :=
    (div_le_div_of_nonneg_right (show N * (N - 1) ≤ N^2 by nlinarith) (by positivity)).trans diag
  have hA : 3 * lost h m e + N * (N / 2^m + N ^ (-0.18:ℝ) / 3) ≤
      N * N ^ (-0.18:ℝ) := by
    linarith only [hd, mul_le_mul_of_nonneg_left diag₁ hn.le,
      mul_pos hn (rpow_pos_of_pos hn (-0.18:ℝ))]
  have hB : N * (N - 1) / 2^m + N ^ (-0.18:ℝ) / 3 + 4 * (lost h m e / N) ≤
      N ^ (-0.18:ℝ) := by
    have aux := (div_le_div_of_nonneg_right hd hn.le)
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hn.ne'] at aux
    linarith only [diag₂,aux]
  have hD (j : ℕ) (hj : j < e) :
      (∑ i, z i * (((Z i j).card:ℝ) - M)^2) ≤ M^2 * N ^ (-β:ℝ) := by
    exact (count_error hm0 hz' (fun i => ((Z i j).card : ℝ)) (r.mean j hj).1
      (r.second j hj)).trans_eq (by ring)
  have hE (j : ℕ) (hj : j < e) :
      (∑ i, z i * candidateError N (firstK h u v m i j) (Z i j)) ≤ M * N ^ (-0.18:ℝ) := by
    refine (mean_candidateError (fun i => firstK h u v m i j) (fun i => Z i j)
      (r.conditional j hj)).trans ?_
    exact (mul_le_mul_of_nonneg_left (r.mean j hj).2 (by positivity)).trans_eq (by ring)
  refine lt_of_le_of_lt ?_ (score_small room.one hm0 h16 he hA hB
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le room.one (by linarith only [hb] : -β ≤ -0.01)) (sq_nonneg M)) le_rfl)
  exact mean_score (K := firstK h u v m) (P := secondK h u v m) (C := Z)
    hn (rpow_pos_of_pos hn _) (rpow_pos_of_pos hn _) hm0
    (fun j hj => first_error h u v z rfl hn hz hz' hj (r.singles j hj))
    (fun j hj => second_error h u v z rfl hn1 hz hz' hj (r.pairs j hj)) hD hE


theorem experiment_lt (room : Room N 0.001) (hf : 0 < fixed h)
    (hs : fixed (h^2) < N ^ (0.804:ℝ))
    (hk : 0 < k) (hk' : k ≤ ⌈N ^ (0.0305:ℝ)⌉₊)
    (hm : m + 1 = ⌈20 * log N⌉₊)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∑ i, z i = 1)
    (r : Estimates h u v z Z m k) :
    (∑ i, z i * experiment h u v (@signs m) weight Z k i) < 1 := by
  have high : (m:ℝ) + 1 ≤ 20 * log N + 1 := by
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,hm]
    exact (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (log_nonneg room.one))).le
  obtain ⟨h16, he, ht⟩ := scales room hk hk'
  have hd := discarded_at h room (by norm_num : (0.001:ℝ) + 0.008 ≤ 0.016) high ht hs
  exact score_at h u v z Z room hf h16 he hd hm hz hz' (by norm_num : (0.01:ℝ) ≤ 0.03) r

open Six.NestPower

set_option exponentiation.threshold 1024 in
/-- From the two meeting counts and the three candidate estimates to
falling-factorial volume at radius 360 k³ ℓ R. -/
theorem volume {G : Subgroup (Perm X)} {D : Perm X → ℝ} {R : ℝ}
    (room : Room N 0.001) (c : Cost G D) (hr : 0 ≤ R)
    (hh : h ∈ G) (hc : D h ≤ R) (hf : N ^ (0.519:ℝ) ≤ fixed h)
    (hs : fixed (h^2) < N ^ (0.804:ℝ))
    (hk : 16^512 ≤ k) (hk' : k ≤ ⌈N ^ (0.0305:ℝ)⌉₊)
    (hm : m + 1 = ⌈20 * log N⌉₊)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∑ i, z i = 1)
    (hcost : ∀ i, 0 < z i → u i ∈ G ∧ D (u i) ≤ R ∧ v i ∈ G ∧ D (v i) ≤ R)
    (loops : ∀ i, 0 < z i → ∀ j < turns k, ∀ x ∈ Z i j,
      Candidate (colour h u i) (colour h v i) j x)
    (r : Estimates h u v z Z m k) :
    (N / 2) ^ k ≤ (Nat.card ↥(balls G D R (360 * k^3 * ⌈20 * log N⌉₊)) : ℝ) := by
  have hf' := (rpow_pos_of_pos (zero_lt_one.trans_le room.one) _).trans_le hf
  have hk0 : 0 < k := (Nat.pow_pos (by decide : 0 < 16)).trans_le hk
  exact from_moments room c hr hh hc hf hk hk' weight_nonneg (weight_total m)
    (fun a => le_of_eq ((signs_length a).trans hm)) hz hz' hcost loops
    (experiment_lt h u v z Z room hf' hs hk0 hk' hm hz hz' r)

end Six.NestMoments
