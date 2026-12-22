import Reduction.ReadInsertBase

/-! §9.1. Charge a single three-test record, including its training
positions, shifts and letters. The two records can use the product
of these alphabet bounds even when they concern the same word X. -/

noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

variable {n t : ℕ} {S : Finset (A n)} {F : Finset (Fin n)} {r : ℝ} {g V : A n}

private def slips (S : Finset (A n)) (r : ℝ) (F : Finset (Fin n)) (t : ℕ) :
    Finset (Slip n t) :=
  (((univ : Finset (Fin (t+1))) ×ˢ pool F t) ×ˢ range (n^4)) ×ˢ
    (ball S (4*r) ×ˢ pool (univ : Finset (Fin n)) t)

/-- Only YD and Q are charged. The remaining entries belong to the
independently chosen test and keep their original ranges. -/
private lemma slip_mem (hr : 0 ≤ r) (powers : ShortPowers S r g (n^4))
    (hv : V ∈ ball S r) {X : A n} (hx : X ∈ ball S r) {a : Test n t}
    (ha : a ∈ tests (ball S r) F t) : slip g V X a ∈ slips S r F t := by
  obtain ⟨h,hu⟩ := mem_product.mp ha
  obtain ⟨hi,h⟩ := mem_product.mp h
  obtain ⟨hy,hd⟩ := mem_product.mp h
  refine mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hi,hd⟩,hu⟩,
    mem_product.mpr ⟨?_,pool_mem.mpr (fun _ => mem_univ _)⟩⟩
  have hp := powers (a.2+1) (Nat.succ_pos _) (Nat.succ_le_of_lt (mem_range.mp hu))
  have h₁ := mem_ball_mul hr hr hy hp
  have h₂ := mem_ball_mul (add_nonneg hr hr) hr h₁ (mem_ball_inv hv)
  exact ball_mono (by linarith : r+r+r+r ≤ 4*r)
    (mem_ball_mul (by positivity) hr h₂ hx)

private lemma three_cost (hr : 0 ≤ r) (hn : 1 < n)
    (ht : t = ⌊volume S r / (100 * log n)⌋₊)
    (slow : 150 * (volume S (36*r) - volume S r) ≤ 11 * volume S r) :
    (((ball S (4*r)).card:ℝ) * (n:ℝ)^t)^3 ≤
      ((ball S r).card:ℝ)^3 * exp (volume S r / 4) := by
  have hb : 0 < ((ball S r).card:ℝ) := Vtlean.NonVN.card_pos _ _
  have hc : 0 < ((ball S (4*r)).card:ℝ) := Vtlean.NonVN.card_pos _ _
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have ht' : (t:ℝ) * (100 * log n) ≤ volume S r := by
    rw [ht,← le_div_iff₀ (by positivity : 0 < 100 * log n)]
    exact Nat.floor_le (div_nonneg (volume_nonneg _ _) (by positivity))
  have hmono : volume S (4*r) ≤ volume S (36*r) :=
    volume_le (ball_mono (by linarith))
  rw [← log_le_log_iff (by positivity) (by positivity),
      log_pow,log_mul hc.ne' (by positivity),log_pow,
      log_mul (by positivity) (by positivity),log_pow,log_exp]
  unfold volume at ht' hmono slow ⊢
  push_cast
  linarith only [ht',hmono,slow]

/-- The price field for the insertion forecast, with no restriction
on the number of letters in the training alphabet. -/
theorem price (hr : 0 ≤ r) (hn : 1 < n) (powers : ShortPowers S r g (n^4))
    (hv : V ∈ ball S r) (ht : t = ⌊volume S r / (100 * log n)⌋₊)
    (slow : 150 * (volume S (36*r) - volume S r) ≤ 11 * volume S r) :
    let B := ball S r
    (((B ×ˢ pool (tests B F t) 3).image (code g V)).card:ℝ) * (B.card:ℝ) ≤
      ((B ×ˢ pool (tests B F t) 3).card:ℝ) * exp (volume S r / 4) := by
  dsimp only
  have sub : ((ball S r ×ˢ pool (tests (ball S r) F t) 3).image (code g V)) ⊆
      pool (slips S r F t) 3 := by
    intro a ha
    obtain ⟨⟨X,v⟩,h,rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hw⟩ := mem_product.mp h
    exact pool_mem.mpr fun i => slip_mem hr powers hv hx (pool_mem.mp hw i)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (Nat.cast_nonneg (α:=ℝ) _)).trans ?_
  simp only [pool_card,slips,tests,card_product,card_univ,Fintype.card_fin,card_range,
    Nat.cast_mul,Nat.cast_pow]
  have a := mul_le_mul_of_nonneg_left (three_cost hr hn ht slow)
    (by positivity : 0 ≤ ((ball S r).card:ℝ) *
      ((((t+1:ℕ):ℝ) * (F.card:ℝ)^t) * (n:ℝ)^4)^3)
  simp only [mul_pow] at a ⊢
  linarith only [a]

end Babai.Alt.Reading.Insert
end
