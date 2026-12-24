import Reduction.Records
import Reduction.Conjugates
import Improved.Scale

/-!
# Amplifying the number of correct signals

For a random intersection of two sets, the factorial moments simplify
because the tuple law is available far past the desired number of hits.
All estimates below apply also to measures with arbitrary real weights.
-/
noncomputable section
open Finset Real Vtlean.NonVN Babai Babai.Alt Equiv Equiv.Perm
namespace Diameter250.Tilt
open Classical
variable {n k i j m t : ℕ} {T D : Finset (Fin n)}
  {G : Type*} {B : Finset G} {μ : Babai.Law B} {σ : G → A n}
  {ε R L : ℝ}

def statistic (μ : Babai.Law B) (X : G → ℕ) (i : ℕ) :=
  μ.mean fun g => slots (X g) i

def count (T D : Finset (Fin n)) (σ : G → A n) (g : G) :=
  (hits T D 1 (σ g)).card

lemma slot_indicator (T D : Finset (Fin n)) (a : A n) (i : ℕ) :
    slots (hits T D 1 a).card i =
      ∑ x ∈ trays i T, ∑ y ∈ trays i D, bit (a • x = y) := by
  have step (x : Tuples n i) :
      (∑ y ∈ trays i D, bit (a • x = y)) = bit (a • x ∈ trays i D) := by
    by_cases h : a • x ∈ trays i D
    · rw [sum_eq_single_of_mem _ h (fun _ _ ne => bit_no ne.symm),bit_yes rfl,bit_yes h]
    rw [bit_no h]
    exact sum_eq_zero fun y hy => bit_no fun e => h (e.symm ▸ hy)
  simp_rw [step]
  rw [bit_sum,←trays_card]
  congr 2
  ext x
  simp only [mem_filter,mem_trays,inside,hits]
  exact ⟨fun h => ⟨fun l => (h l).1,fun l => (h l).2⟩,
    fun h l => ⟨h.1 l,h.2 l⟩⟩

lemma statistic_bounds (h : Spread μ σ k ε) (hi : i ≤ k) :
    let P := slots T.card i * (slots D.card i * (slots n i)⁻¹)
    (1-ε)*P ≤ statistic μ (count T D σ) i ∧
      statistic μ (count T D σ) i ≤ (1+ε)*P := by
  intro P
  have eq : statistic μ (count T D σ) i =
      ∑ x ∈ trays i T, ∑ y ∈ trays i D, μ.prob fun g => σ g • x = y := by
    unfold statistic count
    simp_rw [slot_indicator]
    rw [μ.linear_sum (trays i T) (fun x g => ∑ y ∈ trays i D, bit (σ g • x = y))]
    exact sum_congr rfl fun x _ => μ.linear_sum (trays i D) fun y g => bit (σ g • x = y)
  have const (a : ℝ) :
      a*P = ∑ _x ∈ trays i T, ∑ _y ∈ trays i D, a*(n.descFactorial i:ℝ)⁻¹ := by
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,trays_card,trays_card]
    unfold P slots
    ring
  rw [eq,const,const]
  exact ⟨sum_le_sum fun x _ => sum_le_sum fun y _ => h.lower hi x y,
    sum_le_sum fun x _ => sum_le_sum fun y _ => h.upper hi x y⟩

lemma precise_slots (px : 0 < (n:ℝ)) (size : 10^12*(i:ℝ)^2 ≤ (n:ℝ)) :
    (1-1/10^12)*(n:ℝ)^i ≤ slots n i := by
  have hn : (i:ℝ) ≤ n := by
    have t : (i:ℝ) ≤ (i:ℝ)^2 := by
      exact_mod_cast (show i ≤ i^2 by nlinarith)
    linarith only [size,t,sq_nonneg (i:ℝ)]
  have p : (1-1/10^12:ℝ) ≤ (-(i:ℝ)/n+1)^i := by
    have u : (1-1/10^12:ℝ) ≤ (i:ℝ)*(-(i:ℝ)/n)+1 := by
      field_simp
      linarith only [size]
    apply u.trans
    simpa only [mul_comm,add_comm] using one_add_mul_le_pow
      (show (-2:ℝ) ≤ -(i:ℝ)/n from (le_div_iff₀ px).mpr (by linarith)) i
  refine le_trans (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (n:ℝ)^i)) ?_
  rw [←mul_pow,add_mul,div_mul_cancel₀ _ px.ne',one_mul,neg_add_eq_sub,
    ←Nat.cast_sub (Nat.cast_le.mp hn)]
  unfold slots
  have b : (n-i)^i ≤ n.descFactorial i := (Nat.pow_le_pow_left (by omega) i).trans (Nat.pow_sub_le_descFactorial n i)
  exact_mod_cast b

/-- We can afford an error much smaller than the tail window. -/
def precise (μ : Babai.Law B) (X : G → ℕ) (i : ℕ) (R : ℝ) : Prop :=
  (1-1/10^9)*R^i ≤ statistic μ X i ∧ statistic μ X i ≤ (1+1/10^9)*R^i

lemma precise_hits (h : Spread μ σ k ε) (hk : i ≤ k) (hn : i ≤ n)
    (he : ε ≤ 1/10^12) (np : 0 < (n:ℝ))
    (tp : 0 < (T.card:ℝ)) (dp : 0 < (D.card:ℝ))
    (tn : 10^12*(i:ℝ)^2 ≤ T.card) (dn : 10^12*(i:ℝ)^2 ≤ D.card) :
    precise μ (count T D σ) i ((T.card:ℝ)*D.card/n) := by
  have b := statistic_bounds (T:=T) (D:=D) h hk
  have o := slots_pos hn
  have co := precise_slots np
    (dn.trans (Nat.cast_le.mpr (show D.card ≤ n by simpa using card_le_univ D)))
  have p := slots_le n i
  let e : ℝ := 1-1/10^12
  have ep : 0 < e := by unfold e;norm_num
  have a : (1-1/10^9:ℝ) ≤ e^3 := by unfold e;norm_num
  have c : (1+ε) ≤ (1+1/10^9)*e := by unfold e;linarith only [he]
  constructor
  · refine le_trans ?_ b.1
    rw [div_pow,mul_pow]
    have d := mul_le_mul (precise_slots tp tn) (precise_slots dp dn)
      (show 0 ≤ e*(D.card:ℝ)^i by positivity) (by unfold slots;positivity)
    calc
      _ ≤ e^3 * ((T.card:ℝ)^i*D.card^i/(n:ℝ)^i) :=
        mul_le_mul_of_nonneg_right a (by positivity)
      _ = e * ((e*(T.card:ℝ)^i) * ((e*(D.card:ℝ)^i) * ((n:ℝ)^i)⁻¹)) := by ring
      _ ≤ _ := by
        rw [←mul_assoc (e*(T.card:ℝ)^i),←mul_assoc (slots T.card i)]
        exact mul_le_mul (by unfold e;linarith only [he])
          (mul_le_mul d (inv_anti₀ o p) (by positivity) (by unfold slots;positivity))
          (by positivity) (by linarith only [he])
  refine b.2.trans ?_
  rw [div_pow,mul_pow]
  have x := mul_le_mul_of_nonneg_left co (show (0:ℝ) ≤ 1+1/10^9 by norm_num)
  have u : (1+ε)*(slots n i)⁻¹ ≤ (1+1/10^9)*((n:ℝ)^i)⁻¹ := by
    rw [←div_eq_mul_inv,←div_eq_mul_inv,div_le_div_iff₀ o (by positivity)]
    unfold e at c
    linarith only [x,mul_le_mul_of_nonneg_right c (show 0 ≤ (n:ℝ)^i by positivity)]
  have z := mul_le_mul (slots_le T.card i) (slots_le D.card i)
    (by unfold slots;positivity) (by positivity)
  rw [show (1+ε)*(slots T.card i*(slots D.card i*(slots n i)⁻¹)) =
    slots T.card i*slots D.card i*((1+ε)*(slots n i)⁻¹) by ring]
  exact (mul_le_mul_of_nonneg_left u (by unfold slots;positivity)).trans
    ((mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (1+1/10^9)*((n:ℝ)^i)⁻¹)).trans_eq (by ring))

end Diameter250.Tilt
