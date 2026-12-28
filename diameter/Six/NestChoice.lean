import Six.NestFinish

/-!
# Cost selection with the full law

Lines 1430 and 3198. We may impose an additional restriction of mass at
least 0.9 after the odd path and large fixed set counts. The path count is
the restricted-event version of OrbitAccuracy.exists_paths_of_accuracy.
-/

noncomputable section
open Equiv Finset Classical Real
open Six.OrbitCount Six.OrbitPath Six.OrbitLists Six.OrbitAccuracy Six.OrbitLaw

namespace Six.NestChoice

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V]

private theorem paths_on (Good : V → Prop) (h : Perm α) (hh : h^2 = 1)
    (I : Finset ℕ) (p : V → ℝ) (v : V → Perm α)
    {n f : ℕ} {e : ℝ} (hdeg : Fintype.card α = n)
    (hfix : (univ.filter fun x => h x = x).card = f)
    (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1)
    (hn : 0 < n) (he : 0 ≤ e) (he' : e ≤ 1/8) (hsmall : 16 * I.card * e < ∑ z, if Good z then p z else 0)
    (hf : (n : ℝ) ≤ e * (f : ℝ)^2)
    (hsize : ∀ i ∈ I, 2*i*(f+1+2*i) ≤ n)
    (hd : ∀ i ∈ I, (((2*i+1)+(2*i+1) : ℕ) : ℝ)^2 ≤ e*n)
    (h1 : ∀ i ∈ I, ∀ x y : Fin (2*i+1) ↪ α,
      (1-e)/(n.descFactorial (2*i+1) : ℝ) ≤ event p (fun z => maps (v z) x y))
    (h2 : ∀ i ∈ I, ∀ x y : Fin ((2*i+1)+(2*i+1)) ↪ α,
      event p (fun z => maps (v z) x y) ≤ (1+e)/(n.descFactorial ((2*i+1)+(2*i+1)) : ℝ)) :
    ∃ z, 0 < p z ∧ Good z ∧ ∀ i ∈ I, ∃ y : Fin (2*i+1) ↪ α, IsPath h (v z*h*(v z)⁻¹) y := by
  have hcount (i : ℕ) (hi : i ∈ I) : (f : ℝ) * (n : ℝ)^i / 2 ≤ listCount h i := by
    have heq : listCount h i = f * 2 ^ i * ((n-f)/2).descFactorial i := by
      have hcard := card_left h hh i
      rw [hfix, hdeg] at hcard
      exact (Fintype.card_congr (Equiv.refl _)).trans hcard
    rw [heq]
    exact count_lower hn (hsize i hi)
  have hfpos : 0 < f := by
    by_contra! hh'
    rw [Nat.eq_zero_of_le_zero hh', Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hf
    exact (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).not_ge hf
  have hc (i : ℕ) (hi : i ∈ I) : 0 < listCount h i := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    exact lt_of_lt_of_le (by positivity) (hcount i hi)
  refine exists_paths_on Good h hh I p v
    (fun i => (1-e)/(n.descFactorial (2*i+1) : ℝ))
    (fun i => (1+e)/(n.descFactorial ((2*i+1)+(2*i+1)) : ℝ))
    hp ht hc (fun i hi => single_positive he' (hd i hi))
    (fun _ _ => by positivity) h1 h2 ?_
  calc
    _ ≤ ∑ _i ∈ I, (8*e + 8*e) := sum_le_sum fun i hi =>
      add_le_add (reciprocal_error he he' hf (hd i hi) (hc i hi) (hcount i hi))
        (ratio_error hn he he' (hd i hi))
    _ = 16 * I.card * e := by rw [sum_const, nsmul_eq_mul]; ring
    _ < _ := hsmall


variable {p : V → ℝ} {g : V → Perm α}

theorem large_order_on (Good : V → Prop)
    (good : 0.9 ≤ ∑ z, if Good z then p z else 0) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hm : Marginals p g ⌈10 * log (Fintype.card α)⌉₊ ((Fintype.card α:ℝ)^(-0.005:ℝ)))
    (hn : 10^12 ≤ log (Fintype.card α)) (a : Perm α) (hh : a ^ 2 = 1)
    (hf : (Fintype.card α:ℝ)^(0.5054:ℝ) ≤ ((univ.filter fun x => a x = x).card:ℝ))
    (hf' : ((univ.filter fun x => a x = x).card:ℝ) ≤ (Fintype.card α:ℝ)^(0.808:ℝ)) :
    ∃ i, 0 < p i ∧ Good i ∧ Fintype.card α ^ 3 < orderOf (a * (g i * a * (g i)⁻¹)) := by
  let n := Fintype.card α
  let s := ⌈10 * log n⌉₊
  let f := (univ.filter fun x => a x = x).card
  let e := (n:ℝ)^(-0.005:ℝ)
  obtain ⟨he,heu,he16,hf2,hs2,hsize,_,hn8,_⟩ := Six.OrbitCutoff.cutoff n f hn hf hf'
  have heI : 16 * ((indices s).card:ℝ) * e < ∑ z, if Good z then p z else 0 := by
    have hcard : 2 * ((indices s).card:ℝ) ≤ s := by
      exact_mod_cast (show 2 * (indices s).card ≤ s by simp only [indices,Nat.card_Icc]; omega)
    change 16 * (s:ℝ) * e < 1 at he16
    change 0 < e at he
    linarith only [he16,good,mul_le_mul_of_nonneg_right hcard he.le]
  have hi (i : ℕ) (hit : i ∈ indices s) : 2*i*(f+1+2*i) ≤ n := by
    have a := mem_indices hit
    exact le_trans (Nat.mul_le_mul (by omega) (by omega)) hsize
  have hd (i : ℕ) (hit : i ∈ indices s) :
      (((2*i+1)+(2*i+1) : ℕ) : ℝ)^2 ≤ e*n := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) hs2
    have a := mem_indices hit
    exact_mod_cast (show 2*i+1+(2*i+1) ≤ 2*s by omega)
  obtain ⟨z,hz,hgood,paths⟩ := paths_on Good a hh (indices s) p g
    (n:=n) (f:=f) rfl rfl hp ht (by omega) he.le heu heI hf2 hi hd
    (fun i hit x y => (hm _ (by have := mem_indices hit; change _ ≤ 2*s; omega) x y).1)
    (fun i hit x y => (hm _ (by have := mem_indices hit; change _ ≤ 2*s; omega) x y).2)
  exact ⟨z,hz,hgood,order_of_paths hn8 (Nat.le_ceil _) hh paths⟩

open Six.NestPower Six.NestSquare Six.NestExponents Six.NestThreshold

variable {G : Subgroup (Perm α)} {D : Perm α → ℝ} {R δ ρ : ℝ}
local notation "N" => (Fintype.card α : ℝ)

omit [Fintype α] [DecidableEq α] in
/-- Apply the cost cutoff only at the selection stage. -/
lemma affordable (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hr : 0 < R) (price : (∑ i, p i * D (g i) ^ 2) ≤ R^2 / 10) :
    0.9 ≤ ∑ i, if D (g i) ≤ R then p i else 0 := by
  have bound : (∑ i, (p i - (if D (g i) ≤ R then p i else 0)) * R^2) ≤
      ∑ i, p i * D (g i) ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    split
    · rw [sub_self,zero_mul]
      exact mul_nonneg (hp i) (sq_nonneg _)
    · rename_i hi
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_of_not_ge hi) _) (hp _)
  rw [← sum_mul,sum_sub_distrib,ht] at bound
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  linarith only [bound,price]

lemma step_on (law : Six.NestOpening.Opening p g)
    (hn : 0 < N) (c : Cost G D)
    (hG : ∀ i, 0 < p i → g i ∈ G)
    (good : 0.9 ≤ ∑ i, if D (g i) ≤ R then p i else 0)
    {T : ℝ} (ht : 0 ≤ T) (big : 100000 ≤ T^2 / N) :
    Step (fun x => x ∈ G) D T R := by
  intro x hx hlo _
  have hi := big.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hlo 2) hn.le)
  obtain ⟨i,hp,hd,hfix⟩ := law.choose_on hn (fun i => D (g i) ≤ R) good x hi
  have hg := hG i hp
  have h₁ := G.mul_mem (G.inv_mem hg) hx
  refine ⟨g i, G.mul_mem hx (G.mul_mem h₁ hg), ?_, hfix⟩
  unfold product
  linarith only [hd, c.inv hg, c.mul (G.inv_mem hg) hx, c.mul h₁ hg,
    c.mul hx (G.mul_mem h₁ hg)]


/-- Keeping the full tuple law, use the energy bound to choose each short
conjugator with room for the simultaneous path or product conditions. -/
theorem late {a : Perm α} (c : Cost G D) (room : Room N 0.00001)
    (hn : 10^12 ≤ log N) (hr : 0 < R)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (law : Marginals p g ⌈10 * log N⌉₊ (N ^ (-0.005:ℝ)))
    (hG : ∀ i, 0 < p i → g i ∈ G)
    (price : (∑ i, p i * D (g i) ^ 2) ≤ R^2 / 10)
    (hrho : 0.524 ≤ ρ)
    (move : ∀ x ∈ G, D x ≤ 16 * N ^ surcharge ρ * R → x ≠ 1 → fixed x ≤ 3/4 * N)
    (ha : a ∈ G) (haR : D a ≤ R) (hne : a ≠ 1) (haF : N ^ ρ ≤ fixed a) :
    ∃ w ∈ G, D w ≤ N ^ (surcharge ρ + 0.00001) * R ∧
      N ^ (min ρ 0.6156 - 0.00002) ≤ fixed w ∧
      fixed (w ^ 2) < N ^ (0.809 : ℝ) := by
  have np := zero_lt_one.trans_le room.one
  have big : 1000000000 ≤ N ^ (0.005:ℝ) := by
    rw [rpow_def_of_pos np]
    exact le_trans (by linarith only [hn]) (add_one_le_exp _)
  have nlarge : 1600000000 ≤ Fintype.card α := by
    exact_mod_cast (show 1600000000 ≤ N by linarith only [hn, log_le_sub_one_of_pos np])
  have level : 2 ≤ ⌈10 * log N⌉₊ := by
    exact_mod_cast (show (2:ℝ) ≤ ⌈10 * log N⌉₊ by linarith [Nat.le_ceil (10 * log N)])
  have err : N ^ (-0.005:ℝ) ≤ 0.00000001 := by
    rw [rpow_neg np.le, ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num) big).trans (by norm_num)
  have sq : 100000 ≤ (N ^ (0.808:ℝ))^2 / N := by
    rw [sq, ← rpow_add np, show N ^ ((0.808:ℝ) + 0.808) / N = N ^ (0.808 + 0.808 - 1:ℝ)
      by rw [rpow_sub np,rpow_one]]
    exact (show (100000:ℝ) ≤ 1000000000 by norm_num).trans
      (big.trans (rpow_le_rpow_of_exponent_le room.one (by norm_num)))
  have good := affordable hp ht hr price
  have step := step_on (Six.NestMarginal.opening law hp ht nlarge level err)
    np c hG good (by positivity) sq
  apply Six.NestExponents.late c room (by norm_num) hr.le hrho step move ha haR hne haF
  intro high hh
  have lo : N ^ (0.5054:ℝ) ≤ fixed a :=
    (rpow_le_rpow_of_exponent_le room.one (by linarith)).trans haF
  obtain ⟨i,hi,hc,ho⟩ := large_order_on (fun i => D (g i) ≤ R) good hp ht law hn a hh lo high.le
  refine ⟨g i,hG i hi,hc,lt_of_le_of_lt ?_ ho,fun j hj => Six.OrbitPower.short_sum a _ j hh hj⟩
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end Six.NestChoice
