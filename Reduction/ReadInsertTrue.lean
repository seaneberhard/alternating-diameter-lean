import Reduction.ReadInsertBase
import Reduction.ReadInsertWidth
import Reduction.ReadInsertMiss
import Reduction.ReadInsertUniform
import Reduction.ReadInsertOften

/-! Lemma 9.2. A correct guess is tested at a uniform position of a
completed sample. The candidate count bounds the number of missed
positions for every fixed sample and every word of the ball. -/

noncomputable section
open Finset Real Vtlean.NonVN
namespace Babai.Alt.Reading.Insert
open Classical Decoder

variable {n d t : ℕ} {S : Finset (A n)} {g : A n} {r W Δ : ℝ}

/-- Conditional on Y and the completed input D, the output is YD.
The candidate list retains D throughout since the ball contains Y⁻¹. -/
private theorem miss_position {F : Finset (Fin n)} (hw : 1 < W)
    (hJ : ∀ T : Block n (t+1), ((listImages S r T F).card:ℝ) ≤ 2*exp (2*Δ))
    (cost : log (2*exp (2*Δ)) ≤ ((t:ℝ)+1)*log W*(1/400))
    {Y : A n} (hy : Y ∈ ball S r) {D : Block n (t+1)} (hD : D ∈ pool F (t+1)) :
    (Law.uniform (univ_nonempty (α:=Fin (t+1)))).mean
      (fun i => bit (D i ∉ likely S r F W (outcome (Y,D)) D i)) ≤ 1/400 := by
  have hd : D ∈ listImages S r (outcome (Y,D)) F := by
    refine mem_filter.mpr ⟨mem_reachable.mpr ⟨Y⁻¹,mem_ball_inv hy,?_⟩,pool_mem.mp hD⟩
    exact funext fun i => Y.val.symm_apply_apply (D i)
  have loss := (miss_bound hw hd).trans
    ((log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨D,hd⟩)) (hJ _)).trans cost)
  change ((univ : Finset (Fin (t+1))).card:ℝ)⁻¹ *
    (∑ i : Fin (t+1), bit (D i ∉ likely S r F W (outcome (Y,D)) D i)) ≤ _
  rw [bit_sum _ (fun i => D i ∉ likely S r F W (outcome (Y,D)) D i),
    card_univ,Fintype.card_fin,Nat.cast_succ,inv_mul_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.log_pos hw)
  linarith only [loss]

/-- Sum the miss probabilities over all true inputs. Independence of
the insertion position is used only after averaging the input letter. -/
theorem true_misses (hb : (ball S r).Nonempty) (hf : (colour g d).Nonempty) (hn : 1 ≤ n)
    (hw : 1 < W)
    (hJ : ∀ D : Block n (t+1), ((listImages S r D (colour g d)).card:ℝ) ≤ 2*exp (2*Δ))
    (cost : log (2*exp (2*Δ)) ≤ ((t:ℝ)+1)*log W*(1/400)) :
    ∑ x ∈ colour g d, (one hb hf hn t).prob
      (fun v => ¬ pass g (rule S r (colour g d) W) v x x) ≤
      (colour g d).card * (1/400:ℝ) := by
  let f (i : Fin (t+1)) (Y : A n) (D : Block n (t+1)) :=
    bit (D i ∉ likely S r (colour g d) W (outcome (Y,D)) D i)
  let miss (x : Fin n) (a : Test n t) := ¬pass g (rule S r (colour g d) W) a x x
  have eq (a : Test n t) (x : Fin n) : bit (miss x a) =
      f a.1.1 a.1.2.1 (a.1.1.insertNth ((g^(a.2+1)).val x) a.1.2.2) := by
    simp only [f,Fin.insertNth_apply_same]
    exact congrArg bit (propext (not_congr (rule_hit (S:=S) (r:=r) (F:=colour g d)
      (W:=W) a.1.1 a.1.2.2 a.1.2.1 ((g^(a.2+1)).val x))))
  apply (inv_mul_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hf) : (0:ℝ) < (colour g d).card)).mp
  refine ((Law.uniform hf).swap (one hb hf hn t) (fun x a => bit (miss x a))).le.trans ?_
  simp_rw [eq]
  rw [insert_uniform hb hf hn f]
  apply Law.cap
  intro Y hY
  apply Law.cap
  intro D hD
  exact miss_position hw hJ cost hY hD

/-- Lemma 9.2 in the intrinsic coordinates of the record. The common
input x is uniform and independent of the three tests. -/
theorem right_guess (hb : (ball S r).Nonempty) (p : Peak g d) (hw : 1 < W)
    (hJ : ∀ D : Block n (t+1), ((listImages S r D (colour g d)).card:ℝ) ≤ 2*exp (2*Δ))
    (cost : log (2*exp (2*Δ)) ≤ ((t:ℝ)+1)*log W*(1/400)) :
    (Law.uniform p.positive).mean (fun x =>
      (three hb p.positive (p.pos.trans_le p.top) t).prob
        (fun v => ¬ allPass g (rule S r (colour g d) W) v x x)) < 1/100 := by
  have hn : 1 ≤ n := p.pos.trans_le p.top
  have hf := p.positive
  let l : Rule n t := rule S r (colour g d) W
  have hp : (0:ℝ) < (colour g d).card := Nat.cast_pos.mpr (card_pos.mpr hf)
  change ((colour g d).card:ℝ)⁻¹ * (∑ x ∈ colour g d,
    (three hb hf hn t).prob (fun v => ¬ allPass g l v x x)) < _
  rw [inv_mul_lt_iff₀ hp]
  refine lt_of_le_of_lt (sum_le_sum (fun x _ => miss_three hb hf hn g l x)) ?_
  rw [← mul_sum]
  unfold l
  linarith only [true_misses hb hf hn hw hJ cost,hp]

#print axioms true_misses
#print axioms right_guess

end Babai.Alt.Reading.Insert
end

