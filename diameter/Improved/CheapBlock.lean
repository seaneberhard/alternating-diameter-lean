import Improved.Restriction

/-!
# A bound from the smallest factor of each product constituent

For a product of r dimensions, choose a smallest dimension d.
The other r-1 dimensions have product at least d^(r-1).
This lets us use integer powers throughout the trace calculation.
-/
noncomputable section
open Finset
namespace Diameter250.Parts
variable {I J : Type} [Fintype I] [DecidableEq I]

lemma minimum_price (D : J → ℕ) (a : I → J) {x : ℝ}
    (hx : 0 ≤ x) (big : 2 ≤ Fintype.card I)
    {m c : ℕ} (pay : ∀ i, m * others D a i ≤ c) :
    x^Fintype.card I * ↑(m * ∏ i, D (a i)) ≤
      (∑ i, x^(Fintype.card I-1) * ↑(m * others D a i)) * (1+x^(Fintype.card I-1)*c) := by
  by_cases z : m = 0
  · simp [z]
  have y : (univ : Finset I).Nonempty := card_pos.mp (by rw [card_univ];omega)
  obtain ⟨i,hi,lo⟩ := exists_min_image univ (fun j => D (a j)) y
  have u : D (a i)^(Fintype.card I-1) ≤ others D a i := by
    have p := prod_le_prod (s:=univ.erase i)
      (f:=fun _ => D (a i)) (g:=fun j => D (a j)) (fun j _ => lo j (mem_univ _))
    simpa only [prod_const,card_erase_of_mem hi,card_univ,others] using p
  have v : ((D (a i)):ℝ)^(Fintype.card I-1) ≤ c := by
    exact_mod_cast u.trans ((Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero z)).trans (pay i))
  have eq : x*((D (a i)):ℝ) ≤ 1+x^(Fintype.card I-1)*c := by
    rcases le_total (x*((D (a i)):ℝ)) 1 with low | high
    · exact low.trans (le_add_of_nonneg_right (by positivity))
    apply (le_self_pow₀ high (by omega : Fintype.card I-1 ≠ 0)).trans
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left v (by positivity)).trans
      (le_add_of_nonneg_left zero_le_one)
  have cost := single_le_sum (f:=fun i => x^(Fintype.card I-1)*↑(m*others D a i))
    (fun _ _ => by positivity) hi
  apply le_trans _ (mul_le_mul cost eq (by positivity)
    (sum_nonneg (fun _ _ => by positivity)))
  rw [←prod_erase_mul _ _ hi,others,
    show x^Fintype.card I = x^(Fintype.card I-1)*x by rw [←pow_succ,Nat.sub_add_cancel (by omega)]]
  push_cast
  exact le_of_eq (by ring)

theorem block_price [Fintype J] (D : J → ℕ) (w : (I → J) → ℕ)
    {x : ℝ} (hx : 0 ≤ x) (big : 2 ≤ Fintype.card I)
    {m c : ℕ} (dim : m = ∑ a, w a * ∏ i, D (a i))
    (pay : ∀ i, c = ∑ a, w a * others D a i) :
    x^Fintype.card I * m ≤
      Fintype.card I * (x^(Fintype.card I-1) * c) * (1+x^(Fintype.card I-1)*c) := by
  rw [dim,Nat.cast_sum,Finset.mul_sum]
  have one (a : I → J) (i : I) : w a * others D a i ≤ c := by
    rw [pay i]
    exact single_le_sum (f:=fun b => w b * others D b i) (fun _ _ => Nat.zero_le _) (mem_univ a)
  apply (sum_le_sum (fun a _ => minimum_price D a hx big (one a))).trans
  rw [←Finset.sum_mul,sum_comm]
  have t (i : I) : (∑ a, x^(Fintype.card I-1)*↑(w a*others D a i)) =
      x^(Fintype.card I-1)*c := by rw [pay i,Nat.cast_sum,Finset.mul_sum]
  simp only [t,sum_const,card_univ,nsmul_eq_mul,le_refl]

end Diameter250.Parts
