import Reduction.ReadPeak
import Reduction.ReadTriple

/-! Section 9. Group labels by the reduced ratio of their period to d.
The first test bounds the number of possible inputs. The other two tests
give an inverse square of the denominator, leaving two harmonic sums. -/

noncomputable section

open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Decoder

variable {n d u : ℕ} {W t : ℝ} {g : A n}

private def ratio (g : A n) (d : ℕ) (z : Fin n) : ℕ × ℕ :=
  (period g z / d.gcd (period g z), d / d.gcd (period g z))

private lemma ratio_eq (p : Peak g d) (z : Fin n) :
    period g z * (ratio g d z).2 = d * (ratio g d z).1 := by
  have hp := Nat.gcd_pos_of_pos_left (period g z) p.pos
  apply Nat.eq_of_mul_eq_mul_right hp
  simp only [ratio]
  rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left d (period g z)), mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right d (period g z)), mul_comm]

private lemma ratio_card (p : Peak g d) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((univ.filter fun z => ratio g d z = (a,b)).card : ℝ) ≤
      (colour g d).card * (b : ℝ) / a := by
  let T := univ.filter fun z => ratio g d z = (a,b)
  have rel (z : Fin n) (hz : z ∈ T) : period g z * b = d * a := by
    have e := ratio_eq p z
    rw [(mem_filter.mp hz).2] at e
    exact e
  change (T.card : ℝ) ≤ _
  by_cases h : T.Nonempty
  · obtain ⟨y, hy⟩ := h
    have sub : T ⊆ colour g (period g y) := by
      intro z hz
      exact mem_colour.mpr (Nat.eq_of_mul_eq_mul_right hb ((rel z hz).trans (rel y hy).symm))
    exact (Nat.cast_le.mpr (card_le_card sub)).trans (peak_ratio p ha (rel y hy))
  rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
  positivity

/-- Sum a bound on the expected number of pairs with a given second label. -/
theorem pair_sum (p : Peak g d) (hw : 0 ≤ W) (P : Fin n → ℝ)
    (hp : ∀ z, P z ≤ W * (2 * W / ((d / d.gcd (period g z) : ℕ) : ℝ))^2) :
    ∑ z, P z ≤ 4 * (colour g d).card * W^3 * (1 + log n)^2 := by
  have code (z : Fin n) (_ : z ∈ univ) :
      ratio g d z ∈ Ioc 0 n ×ˢ Ioc 0 n := by
    have hc := Nat.gcd_pos_of_pos_left (period g z) p.pos
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨Nat.div_pos
      (Nat.le_of_dvd (period_pos g z) (Nat.gcd_dvd_right _ _)) hc,
      (Nat.div_le_self _ _).trans (period_le g z)⟩,
      mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd p.pos (Nat.gcd_dvd_left _ _)) hc,
      (Nat.div_le_self _ _).trans p.top⟩⟩
  let c : ℝ := 4 * (colour g d).card * W^3
  calc
    _ ≤ ∑ i ∈ Ioc 0 n ×ˢ Ioc 0 n, c * ((i.1:ℝ)⁻¹ * (i.2:ℝ)⁻¹) := by
      rw [← sum_fiberwise_of_maps_to code P]
      apply sum_le_sum
      rintro ⟨a,b⟩ hab
      have ha := (mem_Ioc.mp (mem_product.mp hab).1).1
      have hb := (mem_Ioc.mp (mem_product.mp hab).2).1
      let T := univ.filter fun z => ratio g d z = (a,b)
      have h (z : Fin n) (hz : z ∈ T) : P z ≤ W * (2 * W / (b:ℝ))^2 := by
        have e : d / d.gcd (period g z) = b := congrArg Prod.snd (mem_filter.mp hz).2
        simpa only [e] using hp z
      refine (sum_le_sum h).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (ratio_card p ha hb) (by positivity :
        0 ≤ W * (2 * W / (b:ℝ))^2)).trans_eq ?_
      change _ = c * ((a:ℝ)⁻¹ * (b:ℝ)⁻¹)
      unfold c
      have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
      have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
      field_simp
      ring
    _ = c * (∑ i ∈ Ioc 0 n, (i:ℝ)⁻¹)^2 := by
      rw [← mul_sum, sum_product, sq]
      simp only [← mul_sum, ← sum_mul]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sum_nonneg fun i _ => by positivity) (reciprocal_sum (p.pos.trans_le p.top)) 2)
        (show 0 ≤ c by unfold c; positivity)

variable {B : Finset (A n)} {l : Look n u} {hb : B.Nonempty}
  {hf : (colour g d).Nonempty}

/-- Expected total size of the lists surviving the three tests, before truncation. -/
theorem expected_pairs (p : Peak g d) (hw : 0 ≤ W) (h : Trained hb hf l W t) :
    ∑ x ∈ colour g d, (run hb hf u 3).mean (fun v => ((options g l v x).card:ℝ)) ≤
      4 * (colour g d).card * W^3 * (1 + log n)^2 := by
  have e (x : Fin n) :
      (run hb hf u 3).mean (fun v => ((options g l v x).card:ℝ)) =
      ∑ z, (run hb hf u 3).prob (fun v => agrees g l v x z) :=
    Law.mean_count _ _ (fun z v => agrees g l v x z)
  simp_rw [e]
  rw [sum_comm]
  exact pair_sum p hw _ (triple h)

/-- The same bound for the reading draft's choice of exponents in [1,N],
including N = n⁴. -/
theorem expected_pairs_shifted {N : ℕ} (p : Peak g d) (hw : 0 ≤ W)
    (h : Trained hb hf l W t) (hN : (range N).Nonempty) (hm : n^2 ≤ N) :
    ∑ x ∈ colour g d,
      (Law.uniform (pool_ready ((hb.product (pool_ready hf u)).product hN) 3)).mean
        (fun v => ((options g l (fun i : Fin 3 => ((v i).1, (v i).2 + 1)) x).card:ℝ)) ≤
      4 * (colour g d).card * W^3 * (1 + log n)^2 := by
  let μ := Law.uniform (pool_ready ((hb.product (pool_ready hf u)).product hN) 3)
  let shift (v : Panel n u 3) : Panel n u 3 := fun i => ((v i).1, (v i).2 + 1)
  have e (x : Fin n) :
      μ.mean (fun v => ((options g l (shift v) x).card:ℝ)) =
      ∑ z, μ.prob (fun v => agrees g l (shift v) x z) :=
    Law.mean_count _ _ (fun z v => agrees g l (shift v) x z)
  change (∑ x ∈ colour g d, μ.mean (fun v => ((options g l (shift v) x).card:ℝ))) ≤ _
  simp_rw [e]
  rw [sum_comm]
  exact pair_sum p hw _ (fun z => triple_shifted h z hN hm)

end Babai.Alt.Reading
end

