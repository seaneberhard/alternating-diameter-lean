import Six.MomentPlacement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith

/-!
Paper, lines 423–437. First sum over the size of the shared fixed set.
Bernoulli's inequality keeps the effect of removing p letters and of
the free arrows below a factor of two, even before relaxing 0.323.
-/

noncomputable section
open Finset Real
namespace Six.MomentPrice

variable {n p q F : ℕ}

private theorem bernoulli {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hq : (q:ℝ)*x ≤ 1/2) : (1+x)^q ≤ 2 := by
  have lower : (1/2:ℝ) ≤ (1 + -x)^q := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith only [hx'] : -2 ≤ -x) q)
    linarith only [hq]
  have a : 0 ≤ (1+x)*(1 + -x) :=
    mul_nonneg (by positivity) (by linarith only [hx'])
  have b : (1+x)*(1 + -x) ≤ 1 := by linarith only [sq_nonneg x]
  have h := mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ (1+x)^q)
  rw [← mul_pow] at h
  linarith only [h.trans (pow_le_one₀ a b)]

/-- The exact binomial expansion bounds the contribution of all possible
common fixed sets. -/
theorem binomial {N : ℕ} {a : ℝ} (h : F ≤ N) (ha : 0 ≤ a) :
    (∑ s ∈ range (q+1), (F.choose s:ℝ) * ((q.choose s : ℝ) / (N.choose s:ℝ)) *
      a^(q-s)) ≤ ((F:ℝ)/N + a)^q := by
  rw [add_pow]
  apply sum_le_sum
  intro s _
  have h' := mul_le_mul_of_nonneg_right (Six.MomentPlacement.choose_ratio_le_pow h s)
    (by positivity : 0 ≤ a^(q-s) * (q.choose s:ℝ))
  convert h' using 1 <;> ring

/-- A finite version with the full exponent 0.323. -/
theorem price_strong (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hf : (F:ℝ) ≤ (n:ℝ)^(677/1000:ℝ)) :
    (∑ s ∈ range (q+1), (F.choose s:ℝ) * ((q.choose s : ℝ) / ((n-p).choose s:ℝ)) *
      (n:ℝ)^(-(43/100:ℝ)*((q-s:ℕ):ℝ))) ≤ 2 * (n:ℝ)^(-(323/1000:ℝ)*(q:ℝ)) := by
  have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le one
  let u := (n:ℝ)^(-(1/10:ℝ))
  let a := (n:ℝ)^(-(323/1000:ℝ))
  have un : 0 ≤ u := Real.rpow_nonneg np.le _
  have an : 0 ≤ a := Real.rpow_nonneg np.le _
  have small : (n:ℝ)^(-(1/100:ℝ)) ≤ 1/10 := by
    rw [Real.rpow_neg np.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) large
  have us : u ≤ 1/10 :=
    (Real.rpow_le_rpow_of_exponent_le one
      (by norm_num : -(1/10:ℝ) ≤ -(1/100:ℝ))).trans small
  have au : a ≤ u :=
    Real.rpow_le_rpow_of_exponent_le one (by norm_num : -(323/1000:ℝ) ≤ -(1/10:ℝ))
  have qu : (q:ℝ)*u ≤ 1/10 := by
    refine (mul_le_mul_of_nonneg_right hq un).trans (le_trans ?_ small)
    unfold u
    rw [← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have pu : (p:ℝ) ≤ u*n := by
    unfold u
    rw [← Real.rpow_add_one np.ne']
    exact hp.trans (Real.rpow_le_rpow_of_exponent_le one (by norm_num))
  have fa : (F:ℝ) ≤ a*n := by
    unfold a
    rw [← Real.rpow_add_one np.ne']
    exact hf.trans (Real.rpow_le_rpow_of_exponent_le one (by norm_num))
  have up := mul_le_mul_of_nonneg_right us np.le
  have pn : p < n := by
    have : (p:ℝ) < n := by linarith only [pu, up, np]
    exact_mod_cast this
  have fn : F ≤ n-p := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sub pn.le]
    linarith only [fa, mul_le_mul_of_nonneg_right au np.le, pu, up, np]

  have factor : (n:ℝ) ≤ (1+2*u)*((n-p:ℕ):ℝ) := by
    rw [Nat.cast_sub pn.le]
    linarith only [mul_le_mul_of_nonneg_left pu (by positivity : 0 ≤ 1+2*u),
      mul_nonneg (mul_nonneg un np.le) (by linarith only [us] : 0 ≤ 1-2*u)]
  have fixed : (F:ℝ) / (n-p:ℕ) ≤ a*(1+2*u) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.sub_pos_of_lt pn) : (0:ℝ) < (n-p:ℕ)), mul_assoc]
    exact fa.trans (mul_le_mul_of_nonneg_left factor an)
  have free : (n:ℝ)^(-(43/100:ℝ)) ≤ a*u := by
    unfold a u
    rw [← Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
  have power : (1+3*u)^q ≤ 2 :=
    bernoulli (by positivity) (by linarith only [us]) (by linarith only [qu])
  simp_rw [Real.rpow_mul_natCast np.le]
  refine (binomial fn (by positivity)).trans ?_
  calc
    _ ≤ (a * (1+3*u))^q :=
      pow_le_pow_left₀ (by positivity) (by linarith only [fixed,free]) _
    _ ≤ 2 * a^q := by
      rw [mul_pow, mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left power (by positivity)

theorem price (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hf : (F:ℝ) ≤ (n:ℝ)^(677/1000:ℝ)) :
    (∑ s ∈ range (q+1), (F.choose s:ℝ) * ((q.choose s : ℝ) / ((n-p).choose s:ℝ)) *
      (n:ℝ)^(-(43/100:ℝ)*((q-s:ℕ):ℝ))) ≤ 2 * (n:ℝ)^(-0.32299*(q:ℝ)) := by
  refine (price_strong hn large hp hq hf).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

/-- Group a signed sum by the cardinality of the common set. The bound
applies even when the fixed alphabet has fewer than q letters. -/
theorem sum_by_card {α : Type*} (A : Finset α) (f : Finset α → ℝ) (g : ℕ → ℝ)
    (vanish : ∀ D, q < D.card → f D = 0)
    (bound : ∀ D, D ⊆ A → D.card ≤ q → f D ≤ g D.card) :
    (∑ D ∈ A.powerset, f D) ≤ ∑ s ∈ range (q+1), (A.card.choose s:ℝ) * g s := by
  classical
  let S := A.powerset.filter (fun D => D.card ≤ q)
  have eq : (∑ D ∈ S, f D) = ∑ D ∈ A.powerset, f D :=
    sum_subset (filter_subset _ _) fun D h hh => vanish D
      (lt_of_not_ge (fun le => hh (mem_filter.mpr ⟨h,le⟩)))
  have hmap : ∀ D ∈ S, D.card ∈ range (q+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
  rw [← eq, ← sum_fiberwise_of_maps_to hmap f]
  refine sum_le_sum fun s hs => ?_
  have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
  have fibre : (S.filter (fun D => D.card = s)) = A.powersetCard s := by
    ext D
    simp only [S, mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hs'⟩,h.2⟩⟩
  rw [fibre, ← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun D hD => ?_
  obtain ⟨hd,he⟩ := mem_powersetCard.mp hD
  exact (bound D hd (he.le.trans hs')).trans_eq (congrArg g he)

theorem total {α : Type*} (A : Finset α) (f : Finset α → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hn : 1 ≤ n) (large : 10 ≤ (n:ℝ)^(1/100:ℝ))
    (hp : (p:ℝ) ≤ (n:ℝ)^(87/10000:ℝ)) (hq : (q:ℝ) ≤ (n:ℝ)^(87/10000:ℝ))
    (hf : (A.card:ℝ) ≤ (n:ℝ)^(677/1000:ℝ))
    (vanish : ∀ D, q < D.card → f D = 0)
    (bound : ∀ D, D ⊆ A → D.card ≤ q → f D ≤
      b * ((q.choose D.card:ℝ) / ((n-p).choose D.card:ℝ)) *
        (n:ℝ)^(-(43/100:ℝ)*((q-D.card:ℕ):ℝ))) :
    (∑ D ∈ A.powerset, f D) ≤ b * (2 * (n:ℝ)^(-0.32299*(q:ℝ))) := by
  let g (s : ℕ) := b * ((q.choose s:ℝ) / ((n-p).choose s:ℝ)) *
    (n:ℝ)^(-(43/100:ℝ)*((q-s:ℕ):ℝ))
  refine (sum_by_card A f g vanish bound).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price hn large hp hq hf) hb)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by unfold g; ring)

end Six.MomentPrice
end
