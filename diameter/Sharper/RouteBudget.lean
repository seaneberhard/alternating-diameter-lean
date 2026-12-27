import ShiftPrice
import Faster.Fixed

/-! A dyadic tuple length large enough to contradict the volume bound
and small enough to fit the common fixed set. -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.RouteBudget
open Classical

variable {n z w : ℕ} {q R : ℝ} {S : Finset (A n)}

/-- Take the last power of two at most a quarter of the volume scale. -/
theorem choose_depth (hn : Room n) (t : Size n q)
    (lo : 20 ≤ z) (hi : z ≤ 200) (zw : z ≤ 2*w) :
    ∃ i : ℕ, 4*((2:ℝ)^i) ≤ (q^w)^2 ∧ (2:ℝ)^i ≤ q^z ∧
      4*(i:ℝ) ≤ q^2 ∧ (⌈q^z⌉₊:ℝ)/10 < (2:ℝ)*(2:ℝ)^i ∧ 2^i+8 ≤ n := by
  have big := t.sliver (show 0 < z by omega)
  obtain ⟨i,lower,upper⟩ := exists_nat_pow_near
    (by linarith only [big] : (1:ℝ) ≤ q^z / 4) (by norm_num : (1:ℝ) < 2)
  rw [pow_succ] at upper
  have cut : 4*(2:ℝ)^i ≤ q^z := by linarith only [lower]
  have low : (2:ℝ)^i ≤ q^z := by linarith only [lower,big]
  have top : q^z ≤ (n:ℝ) := t.below (by omega)
  refine ⟨i,cut.trans ?_,low,?_,?_,?_⟩
  · rw [← pow_mul, Nat.mul_comm w 2]
    exact pow_le_pow_right₀ t.one zw
  · have index := Real.log_le_log (by positivity) (low.trans top)
    rw [Real.log_pow, t.root] at index
    have scale := t.step (by decide : 1 < 2)
    rw [pow_one] at scale
    linarith only [index, scale, t.pos, Real.log_le_sub_one_of_pos t.pos,
      mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) i)]
  · have round := Nat.ceil_lt_add_one (pow_nonneg t.pos.le z)
    linarith only [round,upper,big]
  · have room : 10000 ≤ (n:ℝ) := by exact_mod_cast hn.size
    have fit : (2:ℝ)^i + 8 ≤ (n:ℝ) := by linarith only [cut,top,room]
    exact_mod_cast fit

/-- All tuple images from a single source already force this much volume. -/
theorem reach_volume {k : ℕ} (fit : k+8 ≤ n)
    (reach : Reaches (ball S R) (Tuples n k)) :
    2*(k:ℝ) ≤ volume S R := by
  let x : Tuples n k := Fin.castLEEmb (by omega)
  let tr : MulAction.IsPretransitive (A n) (Tuples n k) := transitive (by omega)
  have h : univ ⊆ reachable S x R := by
    intro y _
    obtain ⟨g,hg⟩ := @MulAction.exists_smul_eq (A n) (Tuples n k) _ tr x y
    obtain ⟨v,hv,eq⟩ := reach x g
    exact mem_reachable.mpr ⟨v,hv,eq.trans hg⟩
  have u := (card_le_card h).trans (show (reachable S x R).card ≤
    (ball S R).card from @card_image_le _ _ _ _ (fun _ _ => Classical.propDecidable _))
  rw [card_univ,tuple_card] at u
  have b : ((3:ℝ)^2)^k ≤ (ball S R).card := by
    exact_mod_cast (Nat.pow_le_pow_left (by omega : 3^2 ≤ n+1-k) k).trans
      ((Nat.pow_sub_le_descFactorial n k).trans u)
  have v := log_le_log (by positivity) b
  rw [log_pow,log_pow,Nat.cast_ofNat] at v
  apply le_trans _ v
  linarith only [mul_le_mul_of_nonneg_left log_three (Nat.cast_nonneg (α:=ℝ) k)]

theorem volume_of_reaches {i : ℕ}
    (price : (⌈q^z⌉₊:ℝ)/10 < 2*(2:ℝ)^i) (fit : 2^i+8 ≤ n)
    (reach : Reaches (ball S R) (Tuples n (2^i))) :
    (⌈q^z⌉₊:ℝ)/10 ≤ volume S R := by
  have lower := reach_volume fit reach
  push_cast at lower
  exact price.le.trans lower

end Diameter250.Faster.Independent.RouteBudget
end
