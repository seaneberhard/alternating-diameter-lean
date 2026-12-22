import Reduction.OverlapBatch

/-! Section 9. A record contributes one to the unnormalised sum of
reciprocal fibre sizes. Here the word projection is injective on each
record cell, before imposing any success event. -/

noncomputable section
open Finset Real Classical Vtlean.NonVN
namespace Babai.Alt.Reading
namespace Fibre

section
variable {G T R : Type*} {W : Finset (G × T)} {ρ : G × T → R}

lemma cell_ready {i : R} (hi : i ∈ W.image ρ) :
    (Report.cell W ρ i).Nonempty := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  exact ⟨z,mem_filter.mpr ⟨hz,rfl⟩⟩

lemma words_ready {i : R} (hi : i ∈ W.image ρ) :
    (Report.words W ρ i).Nonempty :=
  (cell_ready hi).image _

/-- Conditional uniformity stated for all test functions on the word. -/
theorem conditional_uniform (recov : Report.Recovers W ρ)
    {i : R} (hi : i ∈ W.image ρ) (f : G → ℝ) :
    (Law.uniform (cell_ready hi)).mean (fun z => f z.1) =
      (Law.uniform (words_ready hi)).mean f := by
  change ((Report.cell W ρ i).card:ℝ)⁻¹ * (∑ z ∈ Report.cell W ρ i, f z.1) =
    ((Report.words W ρ i).card:ℝ)⁻¹ * ∑ x ∈ Report.words W ρ i, f x
  rw [recov.size,Report.words,sum_image (recov.unique i)]

/-- The numerator counts attained reports, even with unused symbols. -/
theorem reciprocal_eq (hW : W.Nonempty) (recov : Report.Recovers W ρ) :
    (Law.uniform hW).mean (fun z => ((Report.words W ρ (ρ z)).card:ℝ)⁻¹) =
      ((W.image ρ).card:ℝ) / W.card := by
  let f (z : G × T) := ((Report.words W ρ (ρ z)).card:ℝ)⁻¹
  change (W.card:ℝ)⁻¹ * (∑ z ∈ W, f z) = _
  rw [← Report.fold (W:=W) (ρ:=ρ) f,div_eq_inv_mul]
  congr 1
  have one (i : R) (hi : i ∈ W.image ρ) :
      ∑ z ∈ Report.cell W ρ i, f z = 1 := by
    have hp : 0 < ((Report.cell W ρ i).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr (cell_ready hi))
    calc
      _ = ∑ _z ∈ Report.cell W ρ i, ((Report.words W ρ i).card:ℝ)⁻¹ := by
        exact sum_congr rfl fun z hz => by unfold f; rw [(mem_filter.mp hz).2]
      _ = 1 := by rw [sum_const,nsmul_eq_mul,recov.size,mul_inv_cancel₀ hp.ne']
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one]
end

/-- Interface for a joint Overlap batch, pointwise in its auxiliary index. -/
theorem batch_reciprocal {n p : ℕ} {P : Tuples n p} {B : Finset (A n)}
    {lo hi U s L : ℝ} (b : Overlap.Batch B P lo hi U s L)
    (hb : B.Nonempty) {v : b.Index} (hv : v ∈ b.D) :
    (Law.uniform (hb.product b.ready)).mean (fun z =>
      ((Report.words (B ×ˢ b.pool) (b.code v) (b.code v z)).card:ℝ)⁻¹) ≤
      s / B.card := by
  have h := b.reports v hv
  rw [reciprocal_eq _ h.reverse]
  have hp : 0 < ((B ×ˢ b.pool).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (hb.product b.ready))
  have hb' : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hb)
  rw [div_le_div_iff₀ hp hb',mul_comm s]
  exact h.count

/-! Two records with three tests apiece. We allow arbitrary (fixed) V in
each test, in particular the same V on each block of three indices.
The exponent, training string and insertion index are all recorded. -/

open Decoder
variable {n t : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n}
  {F : Finset (Fin n)} {V : Fin 6 → A n}

abbrev Schedule (n t : ℕ) := Fin 6 → Block n t × ℕ × Fin (t+1)

def schedules (F : Finset (Fin n)) (t : ℕ) : Finset (Schedule n t) :=
  pool (pool F t ×ˢ Icc 1 (n^4) ×ˢ univ) 6

abbrev TrialSpace (n t : ℕ) := A n × Schedule n t × (Fin 6 → A n)

def space (B : Finset (A n)) (F : Finset (Fin n)) (t : ℕ) : Finset (TrialSpace n t) :=
  B ×ˢ (schedules F t ×ˢ pool B 6)

lemma schedules_ready (hn : 1 ≤ n) (hf : F.Nonempty) (t : ℕ) :
    (schedules F t).Nonempty :=
  pool_ready ((pool_ready hf t).product
    ((show (Icc 1 (n^4)).Nonempty from
      ⟨1,mem_Icc.mpr ⟨le_rfl,one_le_pow₀ hn⟩⟩).product univ_nonempty)) 6

lemma space_ready (S : Finset (A n)) (r : ℝ) (hn : 1 ≤ n) (hf : F.Nonempty) (t : ℕ) :
    (space (ball S r) F t).Nonempty := by
  have hb : (ball S r).Nonempty := ⟨1,one_ball _ _⟩
  exact hb.product ((schedules_ready hn hf t).product (pool_ready hb 6))

def record (g : A n) (V : Fin 6 → A n) (z : TrialSpace n t) :
    Schedule n t × (Fin 6 → Block n t × A n) :=
  (z.2.1,fun j => (outcome (z.2.2 j,(z.2.1 j).1),
    z.2.2 j * g^(z.2.1 j).2.1 * (V j)⁻¹ * z.1))

/-- Once X and the report are known, cancellation recovers each Y. -/
theorem reconstruct (g : A n) (V : Fin 6 → A n) (W : Finset (TrialSpace n t)) :
    Report.Recovers W (record g V) := by
  rintro ⟨x,d,y⟩ _ ⟨x',d',y'⟩ _ e (h : x = x')
  subst x'
  have hd : d = d' := congrArg Prod.fst e
  subst d'
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change y = y'
  funext j
  have a : y j * g^(d j).2.1 * (V j)⁻¹ * x =
           y' j * g^(d j).2.1 * (V j)⁻¹ * x :=
    congrArg (fun u => (u.2 j).2) e
  exact mul_right_cancel (mul_right_cancel (mul_right_cancel a))

lemma record_count (hr : 0 ≤ r) (powers : ShortPowers S r g (n^4))
    (hv : ∀ j, V j ∈ ball S r) (F : Finset (Fin n)) (t : ℕ) :
    ((space (ball S r) F t).image (record g V)).card ≤
      (schedules F t).card * (n^t * (ball S (4*r)).card)^6 := by
  let alphabet := schedules F t ×ˢ pool (pool (univ : Finset (Fin n)) t ×ˢ ball S (4*r)) 6
  have sub : (space (ball S r) F t).image (record g V) ⊆ alphabet := by
    intro a ha
    obtain ⟨⟨x,d,y⟩,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    obtain ⟨hd,hy⟩ := mem_product.mp hy
    refine mem_product.mpr ⟨hd,pool_mem.mpr ?_⟩
    intro j
    have hh : (d j).2.1 ∈ Icc 1 (n^4) :=
      (mem_product.mp (mem_product.mp (pool_mem.mp hd j)).2).1
    obtain ⟨lo,hi⟩ := mem_Icc.mp hh
    have a := mem_ball_mul hr hr (pool_mem.mp hy j) (powers _ lo hi)
    have b := mem_ball_mul (add_nonneg hr hr) hr a (mem_ball_inv (hv j))
    refine mem_product.mpr ⟨pool_mem.mpr (fun i => mem_univ _),?_⟩
    exact ball_mono (by linarith : r+r+r+r ≤ 4*r)
      (mem_ball_mul (by positivity) hr b hx)
  simpa only [alphabet,card_product,pool_card,card_univ,Fintype.card_fin] using card_le_card sub

theorem six_reciprocal (hr : 0 ≤ r) (hn : 1 ≤ n) (hf : F.Nonempty)
    (powers : ShortPowers S r g (n^4)) (hv : ∀ j, V j ∈ ball S r) (t : ℕ) :
    (Law.uniform (space_ready S r hn hf t)).mean (fun z =>
      ((Report.words (space (ball S r) F t) (record g V) (record g V z)).card:ℝ)⁻¹) ≤
      ((n:ℝ)^t * (ball S (4*r)).card)^6 / ((ball S r).card:ℝ)^7 := by
  rw [reciprocal_eq _ (reconstruct g V _)]
  have hd : 0 < ((schedules F t).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (schedules_ready hn hf t))
  have hb : 0 < ((ball S r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨1,one_ball _ _⟩)
  have hp : 0 < ((space (ball S r) F t).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (space_ready S r hn hf t))
  have count := (Nat.cast_le (α:=ℝ)).mpr (record_count hr powers hv F t)
  rw [div_le_div_iff₀ hp (pow_pos hb 7)]
  simp only [Nat.cast_mul,Nat.cast_pow] at count
  refine (mul_le_mul_of_nonneg_right count (pow_pos hb 7).le).trans_eq ?_
  rw [show (space (ball S r) F t).card =
      (ball S r).card * ((schedules F t).card * (ball S r).card^6) by
        simp only [space,card_product,pool_card],Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  ring

end Fibre
end Babai.Alt.Reading
end

noncomputable section
open Finset Real Classical Vtlean.NonVN
namespace Babai.Alt.Reading.Fibre
variable {n t : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n}
  {F : Finset (Fin n)} {V : Fin 6 → A n}

/-- Section 9 with the actual floor and a sufficient growth constant.
The inequality holds conditionally for each choice of V, hence also
when a different distribution chooses V before the experiment. -/
theorem six_exponential (hr : 0 ≤ r) (hn : 1 < n) (hf : F.Nonempty)
    (powers : ShortPowers S r g (n^4)) (hv : ∀ j, V j ∈ ball S r)
    (ht : t = ⌊volume S r / (100 * log n)⌋₊)
    (slow : 150 * (volume S (36*r) - volume S r) ≤ 11 * volume S r) :
    (Law.uniform (space_ready S r hn.le hf t)).mean (fun z =>
      ((Report.words (space (ball S r) F t) (record g V) (record g V z)).card:ℝ)⁻¹) ≤
      exp (-(volume S r)/2) := by
  refine (six_reciprocal hr hn.le hf powers hv t).trans ?_
  have hb : 0 < ((ball S r).card:ℝ) := Vtlean.NonVN.card_pos _ _
  have hc : 0 < ((ball S (4*r)).card:ℝ) := Vtlean.NonVN.card_pos _ _
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have ht' : (t:ℝ) * (100 * log n) ≤ volume S r := by
    rw [ht,← le_div_iff₀ (by positivity : 0 < 100 * log n)]
    exact Nat.floor_le (div_nonneg (volume_nonneg _ _) (by positivity))
  have hmono : volume S (4*r) ≤ volume S (36*r) :=
    volume_le (ball_mono (by linarith))
  rw [← log_le_log_iff (by positivity) (exp_pos _),
      log_div (by positivity) (by positivity),log_pow,log_mul (by positivity) hc.ne',
      log_pow,log_pow,log_exp]
  unfold volume at ht' hmono slow ⊢
  push_cast
  linarith only [ht',hmono,slow]

end Babai.Alt.Reading.Fibre
end
