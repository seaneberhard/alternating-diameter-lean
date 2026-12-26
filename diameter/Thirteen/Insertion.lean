import Reduction.ReadInsertUniform
import Reduction.ReadInsertWidth
import Reduction.ReadInsertMiss

/-! Section 5. Read the completed list from the left and count the positions
at which the correct letter fails the test. We can fix one position for
both independent tests after averaging over the input letter. -/

noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

variable {n u : ℕ} {S : Finset (A n)} {F : Finset (Fin n)} {r W J t : ℝ}

/-- Given the completed list and the word, only the position is random. -/
theorem miss_position13 (hw : 1 < W)
    (hJ : ∀ D : Block n (u+1), ((listImages S r D F).card:ℝ) ≤ J)
    (cost : log J ≤ ((u:ℝ)+1) * log W * t)
    {Y : A n} (hy : Y ∈ ball S r) {D : Block n (u+1)} (hD : D ∈ pool F (u+1)) :
    (Law.uniform (univ_nonempty (α:=Fin (u+1)))).mean
      (fun i => bit (D i ∉ likely S r F W (outcome (Y,D)) D i)) ≤ t := by
  have hd : D ∈ listImages S r (outcome (Y,D)) F := by
    refine mem_filter.mpr ⟨mem_reachable.mpr ⟨Y⁻¹,mem_ball_inv hy,?_⟩,pool_mem.mp hD⟩
    exact funext fun i => Y.val.symm_apply_apply (D i)
  have loss := (miss_bound hw hd).trans
    ((log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨D,hd⟩)) (hJ _)).trans cost)
  change ((univ : Finset (Fin (u+1))).card:ℝ)⁻¹ *
    (∑ i : Fin (u+1), bit (D i ∉ likely S r F W (outcome (Y,D)) D i)) ≤ _
  rw [bit_sum _ (fun i => D i ∉ likely S r F W (outcome (Y,D)) D i),
    card_univ,Fintype.card_fin,Nat.cast_succ,inv_mul_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.log_pos hw)
  linarith only [loss]

/-- The miss probability with an independent uniform insertion position. -/
theorem uniform_insertion (hb : (ball S r).Nonempty) (hf : F.Nonempty) (hw : 1 < W)
    (hJ : ∀ D : Block n (u+1), ((listImages S r D F).card:ℝ) ≤ J)
    (cost : log J ≤ ((u:ℝ)+1) * log W * t) :
    (Law.uniform (univ_nonempty (α:=Fin (u+1)))).mean (fun i =>
      (Law.uniform (hb.product (pool_ready hf u))).mean fun v =>
        (Law.uniform hf).prob fun x => ¬ hit (rule S r F W i) v x) ≤ t := by
  let f (i : Fin (u+1)) (Y : A n) (D : Block n (u+1)) :=
    bit (D i ∉ likely S r F W (outcome (Y,D)) D i)
  have fixed (i : Fin (u+1)) :
      (Law.uniform (hb.product (pool_ready hf u))).mean
        (fun v => (Law.uniform hf).prob fun x => ¬ hit (rule S r F W i) v x) =
      (Law.uniform hb).mean (fun Y => (Law.uniform (pool_ready hf (u+1))).mean (f i Y)) := by
    rw [Law.uniform_pair hb (pool_ready hf u)]
    apply Law.congr
    intro Y _
    refine Eq.trans ?_ (insert_pool hf i (f i Y))
    apply Law.congr
    intro D _
    rw [Law.prob]
    apply Law.congr
    intro x _
    simp only [f,Fin.insertNth_apply_same]
    exact congrArg bit (propext (not_congr (rule_hit (S:=S) (r:=r) (F:=F) (W:=W) i D Y x)))
  have hi := univ_nonempty (α:=Fin (u+1))
  refine ((Law.uniform hi).congr (fun i _ => fixed i)).le.trans ?_
  refine (Law.swap (Law.uniform hi) (Law.uniform hb)
    (fun i Y => (Law.uniform (pool_ready hf (u+1))).mean (f i Y))).le.trans ?_
  apply Law.cap
  intro Y hy
  refine (Law.swap (Law.uniform hi) (Law.uniform (pool_ready hf (u+1)))
    (fun i => f i Y)).le.trans ?_
  apply Law.cap
  intro D hD
  exact miss_position13 hw hJ cost hy hD

/-- A single position suffices for the decoder used by both tests. -/
theorem learn_insertion (hb : (ball S r).Nonempty) (hf : F.Nonempty) (hw : 1 < W)
    (hJ : ∀ D : Block n (u+1), ((listImages S r D F).card:ℝ) ≤ J)
    (cost : log J ≤ ((u:ℝ)+1) * log W * t) :
    ∃ l : Look n u, Trained hb hf l W t := by
  let err (i : Fin (u+1)) := (Law.uniform (hb.product (pool_ready hf u))).mean
    (fun v => (Law.uniform hf).prob fun x => ¬ hit (rule S r F W i) v x)
  have hi := univ_nonempty (α:=Fin (u+1))
  obtain ⟨i,_,hmin⟩ := exists_min_image univ err hi
  refine ⟨rule S r F W i,fun D U y => rule_width (zero_lt_one.trans hw) i D U y,?_⟩
  exact ((Law.uniform hi).lower err (err i) hmin).trans (uniform_insertion hb hf hw hJ cost)

end Babai.Alt.Reading.Insert
end
