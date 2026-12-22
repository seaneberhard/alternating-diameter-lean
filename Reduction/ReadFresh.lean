import Reduction.Conjugates

/-! Sections 6 and 7. Conditional estimates are given as joint probability
bounds, so they apply even to a transcript of probability zero. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Nest Paths Blocks

variable {n b : ℕ} {B : Finset (Tape n b)} {ν : Law B}
  {P W : Finset (Fin n)} {i : Fin b} {x y : Fin n}
  {C : Tape n b → Prop} {N p D F : ℝ}

/-- The comparison experiment for any number of conjugates, including three. -/
theorem fresh_model (hn : 0 < (n:ℝ)) (g : A n) (b : ℕ) :
    Paths.Model (tapes (randomPerm n) (Many.turn g) b) ∅ (n:ℝ)
      ((moved g).card/(n:ℝ)) := by
  apply Blocks.tape_model _ (fun _ _ _ e => False.elim (notMem_empty _ e)) _ (by simp) hn
    (by positivity) ((div_le_one hn).mpr (Nat.cast_le.mpr (support_bound g)))
  · intro v _ f
    refine Eq.trans ?_ (perm_right v⁻¹ (fun w => f (Many.turn g w)))
    apply Law.congr
    intro w _
    simp only [Many.turn,mul_inv_rev,inv_inv,mul_assoc]
  intro w _
  have e := Equiv.Perm.support_conj (σ:=w⁻¹) (τ:=g.val)
  rw [inv_inv] at e
  rw [Many.turn,e,card_map,mul_div_cancel₀ _ hn.ne']

/-- Only the endpoints of arrows exposed in the chosen permutation need
to be added to the set of protected letters. -/
theorem fresh_arrows (sym : Paths.Symmetric P ν)
    (A : Fin b → Finset (Fin n × Fin n)) (i : Fin b) :
    Paths.Stable ν i (P ∪ ((A i).image Prod.fst ∪ (A i).image Prod.snd))
      (fun Y => ∀ j, ∀ a ∈ A j, Y j a.1 = a.2) := by
  apply stable_of_cell sym subset_union_left
  intro Y v h hv j a ha
  by_cases e : j = i
  · subst j
    have hx : v⁻¹ a.1 = a.1 :=
      hv.inv _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem Prod.fst ha)))
    have hy : v a.2 = a.2 :=
      hv _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem Prod.snd ha)))
    rw [at_colour, Equiv.Perm.mul_apply, hx, Equiv.Perm.mul_apply, h i a ha, hy]
  rw [elsewhere e]
  exact h j a ha

private lemma hit_price
    (a : ((n:ℝ) - W.card - 1) * Paths.mass ν i C x y ≤ ν.prob C)
    (hh : (W.card:ℝ) ≤ D) (hd : D + 1 < n) :
    Paths.mass ν i C x y ≤ ((n:ℝ) - D - 1)⁻¹ * ν.prob C := by
  rw [le_inv_mul_iff₀ (show 0 < (n:ℝ) - D - 1 by linarith only [hd])]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hh] :
    (n:ℝ) - D - 1 ≤ (n:ℝ) - W.card - 1)
    (show 0 ≤ Paths.mass ν i C x y from ν.prob_nonneg _)).trans a

/-- The target may already occur in the transcript. -/
theorem fresh_source (s : Paths.Stable ν i W C) (hx : x ∉ W) (ne : x ≠ y)
    (hh : (W.card:ℝ) ≤ D) (hd : D + 1 < n) :
    Paths.mass ν i C x y ≤ ((n:ℝ) - D - 1)⁻¹ * ν.prob C :=
  hit_price (s.source hx ne) hh hd

/-- At the last differing step the source may already have appeared. -/
theorem fresh_target (s : Paths.Stable ν i W C) (hy : y ∉ W) (ne : x ≠ y)
    (hh : (W.card:ℝ) ≤ D) (hd : D + 1 < n) :
    Paths.mass ν i C x y ≤ ((n:ℝ) - D - 1)⁻¹ * ν.prob C :=
  hit_price ((s.target hy ne).trans Paths.flow_le) hh hd

/-- If the target has appeared in this permutation, all unused sources
are interchangeable and there is no loss of one in the denominator. -/
theorem fresh_to_seen (s : Paths.Stable ν i W C) (hx : x ∉ W) (hy : y ∈ W)
    (hh : (W.card:ℝ) ≤ D) (hd : D < n) :
    Paths.mass ν i C x y ≤ ((n:ℝ) - D)⁻¹ * ν.prob C := by
  have a (z : Fin n) (hz : z ∉ W) :
      ν.prob (fun Y => C Y ∧ (Y i)⁻¹ y = z) = Paths.mass ν i C x y := by
    have hv := swap_fixes hx hz
    have e := s.rotate (x:=x) (y:=y) hv
    rw [hv y hy, Equiv.swap_apply_left] at e
    refine Eq.trans ?_ e
    exact ν.prob_congr (fun Y _ => and_congr_right fun _ =>
      (Y i).symm_apply_eq.trans eq_comm)
  rw [le_inv_mul_iff₀ (sub_pos.mpr hd)]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hh (n:ℝ))
    (show 0 ≤ Paths.mass ν i C x y from ν.prob_nonneg _)).trans
      (one_label a C (fun _ h _ => h))

/-- Exact fixed-point cost when every sample moves a proportion p. -/
theorem fresh_fixed (h : Paths.Model ν ∅ n p) (s : Paths.Stable ν i W C)
    (hx : x ∉ W) (hf : (n:ℝ) * (1-p) ≤ F)
    (hh : (W.card:ℝ) ≤ D) (hd : D < n) :
    Paths.mass ν i C x x ≤ F / ((n:ℝ)-D) * ν.prob C := by
  have split : Paths.mass ν i C x x + Paths.flow ν i C x = ν.prob C :=
    ν.partition C (fun Y => Y i x = x)
  have a := (h.flow_bounds s (empty_subset W) hx).2
  rw [card_empty, Nat.cast_zero, sub_zero] at a
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hd)]
  have sp := congrArg (fun r : ℝ => ((n:ℝ)-W.card)*r) split
  linarith only [a, sp, mul_le_mul_of_nonneg_right hf (ν.prob_nonneg C),
    mul_le_mul_of_nonneg_right hh
      (show 0 ≤ Paths.mass ν i C x x from ν.prob_nonneg _)]

/-- Uniform error for the fraction of moved letters outside P after
exposing at most W.card - P.card further labels. -/
theorem fresh_motion (h : Paths.Model ν P N p) (s : Paths.Stable ν i W C)
    (a : P ⊆ W) (hx : x ∉ W) :
    |Paths.flow ν i C x - p * ν.prob C| ≤
      ((W.card:ℝ) - P.card) / N * ν.prob C := by
  obtain ⟨lo, hi⟩ := h.flow_bounds s a hx
  have hw : 0 ≤ (W.card:ℝ) - P.card := sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card a))
  have size : (n:ℝ) - W.card = N - ((W.card:ℝ) - P.card) := by linarith only [h.size]
  rw [size] at lo hi
  have f : 0 ≤ Paths.flow ν i C x := ν.prob_nonneg _
  have g : Paths.flow ν i C x ≤ ν.prob C := Paths.flow_le
  rw [div_mul_eq_mul_div, abs_le, ← neg_div, div_le_iff₀ h.pos, le_div_iff₀ h.pos]
  constructor
  · linarith only [hi, mul_nonneg hw f]
  linarith only [lo, mul_le_mul_of_nonneg_left g hw]

end Babai.Alt.Reading
end

