import Reduction.AgreeDouble

/-! The lists alone pay for the tuple term in the agreement gap. -/
namespace Babai.Alt.Endgame
open Overlap Real Vtlean.NonVN Finset

/-- Each occurring period contributes at least that many labels. Thus if
the largest colour has size m, at most m periods occur and n ≤ m². -/
private theorem large_colour {n : ℕ} (g : A n) (hn : 1 ≤ n) :
    ∃ d, 0 < d ∧ d ≤ n ∧ √(n:ℝ) ≤ ((colour g d).card:ℝ) := by
  obtain ⟨d,hd,best⟩ := exists_max_image (Icc 1 n) (fun j => (colour g j).card)
    (nonempty_Icc.mpr hn)
  let m := (colour g d).card
  have bound (x : Fin n) : period g x ≤ m :=
    (period_le_colour _ _).trans (best _ (mem_Icc.mpr ⟨period_pos g x,period_le g x⟩))
  have count : (univ : Finset (Fin n)).card ≤ m * (Icc 1 m).card := by
    refine card_le_mul_card_image_of_maps_to (f:=period g)
      (fun x _ => mem_Icc.mpr ⟨period_pos _ _,bound x⟩) m ?_
    intro j hj
    exact best j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans
      (show m ≤ n by simpa using card_le_univ (colour g d))⟩)
  have size : n ≤ m^2 := by simpa [sq] using count
  exact ⟨d,(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast size⟩⟩

/-- A level-k law reaches every injective k-tuple in the largest colour.
The list bound on these images absorbs k log n into the volume increment. -/
theorem list_gain {n k : ℕ} {r : ℝ} {S : Finset (A n)} {g : A n}
    (hn : Large n) (lists : ListData S r g) (hk : 1 ≤ k)
    (small : (k:ℝ) ≤ (n:ℝ)^(1/4:ℝ)) (lev : Level S r k) :
    Agreement.expense S r k ≤ 6*(volume S (36*r)-volume S r) := by
  have hkn := lev.1
  have hn1 : 1 ≤ n := by omega
  obtain ⟨d,hd,top,big⟩ := large_colour g hn1
  let F := colour g d
  let x : Tuples n k := Fin.castLEEmb (by omega)
  have sub : ball S r ⊆ ball S (2*(⌊r⌋₊:ℝ)) := by
    have eq : ball S (⌊r⌋₊:ℝ) = ball S r := by simp [ball]
    rw [← eq]
    exact ball_mono (by linarith [Nat.cast_nonneg (α:=ℝ) ⌊r⌋₊])
  have images : (univ : Finset (Fin k ↪ ↥F)).card ≤
      (listImages S (2*(⌊r⌋₊:ℝ)) x F).card := by
    refine card_le_card_of_injOn (fun y => ⇑(inLabels k F y)) ?_ ?_
    · intro y _
      obtain ⟨u,hu,e⟩ := lev.transport hk x (inLabels k F y)
      refine mem_filter.mpr ⟨mem_reachable.mpr ⟨u,sub hu,?_⟩,fun i => (y i).property⟩
      exact congrArg (fun z : Tuples n k => ⇑z) e
    · intro y _ z _ e
      exact (inLabels k F).injective (Function.Embedding.ext (congrFun e))
  rw [card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe] at images
  have price := desc_size (by linarith [hn.L]) hn1 hk small big
    ((Nat.cast_le.mpr images).trans (lists.images x hd top))
  unfold Agreement.expense
  linarith only [price]

end Babai.Alt.Endgame
