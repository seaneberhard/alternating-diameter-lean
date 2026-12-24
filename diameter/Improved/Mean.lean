import Improved.Two

/-!
# Upper moments and the mean of a count
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {budget : ℕ}
variable {B : Finset (A n)} {μ : Babai.Law B}
variable {Y : Sym n → Finset (Fin n)} {U : Finset (Fin n)} {i j l : Fin n}

def expected (W : Finset (Fin n)) (d : ℕ) := W.card*((d:ℝ)/n)

lemma expected_nn (W : Finset (Fin n)) (d : ℕ) : 0 ≤ expected W d := by
  unfold expected; positivity

variable {η : ℝ}

lemma rate_total (W : Finset (Fin n)) (d : ℕ) :
    (W.card:ℝ)*rate n d η = (1+3*η)*expected W d := by
  unfold rate expected
  ring

lemma tally_linear (μ : Babai.Law B) (Y : Sym n → Finset (Fin n))
    (W : Finset (Fin n)) (f : Sym n → ℝ) :
    μ.mean (fun w => tally Y W w.val*f w.val) =
    ∑ i ∈ W, μ.mean (fun w => hit Y i w.val*f w.val) := by
  simp only [tally,sum_mul]
  exact μ.linear_sum W (fun i w => hit Y i w.val*f w.val)

variable (a : Target μ T Y d η) (h : Sample μ η budget) (hw : ∀ i ∈ W, i ∉ T)
include a h hw

lemma Target.mean_lo :
    (1-5*η)*expected W d ≤ μ.mean (fun w => tally Y W w.val) := by
  have b := sum_le_sum (s:=W) fun i hi => a.lo h (hw i hi)
  rw [sum_const,nsmul_eq_mul,mul_left_comm,←μ.linear_sum W (fun i w => hit Y i w.val)] at b
  exact b

lemma Target.mean_hi :
    μ.mean (fun w => tally Y W w.val) ≤ (1+3*η)*expected W d := by
  have b := sum_le_sum (s:=W) fun i hi => a.hi h (hw i hi)
  rw [sum_const,nsmul_eq_mul,rate_total,←μ.linear_sum W (fun i w => hit Y i w.val)] at b
  exact b

lemma Target.weighted {V : Finset (Fin n)} (v : T.card + V.card < max 3 (min 4 budget))
    {F : Sym n → ℝ} (q : Queries (T ∪ V) F) (p : ∀ σ, 0 ≤ F σ) :
    μ.mean (fun w => F w.val*tally Y W w.val) ≤
      (V.card+(1+3*η)*expected W d)*μ.mean (fun w => F w.val) := by
  let e := μ.mean (fun w => F w.val)
  have pe : 0 ≤ e := μ.lower _ _ fun w _ => p _
  have c (i : Fin n) (hi : i ∈ W) :
      μ.mean (fun w => F w.val*hit Y i w.val) ≤ (bit (i ∈ V)+rate n d η)*e := by
    by_cases z : i ∈ V
    · rw [bit_yes z]
      exact (μ.mono (g:=fun w => F w.val) fun w _ =>
        mul_le_of_le_one_right (p _) (bit_le _)).trans (le_mul_of_one_le_left pe
          (by linarith only [h.rate_nn d]))
    rw [bit_no z,zero_add]
    exact a.cost h subset_union_left (by have := card_union_le T V;omega)
      (by simp [hw i hi,z]) q p
  simp only [tally,mul_sum]
  rw [μ.linear_sum W (fun i w => F w.val*hit Y i w.val)]
  apply (sum_le_sum c).trans
  rw [←sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,bit_sum,rate_total]
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr
    (card_le_card (show (W.filter fun i => i ∈ V) ⊆ V from fun _ e => (mem_filter.mp e).2))) _) pe

lemma Target.second_hi :
    μ.mean (fun w => tally Y W w.val ^2) ≤
      (1+(1+3*η)*expected W d)*μ.mean (fun w => tally Y W w.val) := by
  have e (i : Fin n) (_ : i ∈ W) := a.weighted h hw
    (by rw [card_singleton]; have := a.small;omega :
      T.card + ({i} : Finset (Fin n)).card < max 3 (min 4 budget)) (a.probe subset_union_left
      (mem_union_right T (mem_singleton_self i))) (fun _ => bit_pos _)
  simp only [card_singleton,Nat.cast_one] at e
  simp only [sq]
  rw [tally_linear μ Y W (tally Y W)]
  apply (sum_le_sum e).trans_eq
  rw [←mul_sum,←μ.linear_sum W (fun i w => hit Y i w.val)]
  rfl

omit a h hw in
lemma square_linear (μ : Babai.Law B) (Y : Sym n → Finset (Fin n))
    (W : Finset (Fin n)) (f : Sym n → ℝ) :
    μ.mean (fun w => tally Y W w.val^2*f w.val) =
    ∑ i ∈ W, ∑ j ∈ W, μ.mean (fun w => hit Y i w.val*hit Y j w.val*f w.val) := by
  simp only [sq,tally,sum_mul,mul_sum]
  simp_rw [←μ.linear_sum]
  exact μ.congr fun _ _ => sum_comm

lemma Target.third_hi (slots : T.card + 2 < max 3 (min 4 budget)) :
    μ.mean (fun w => tally Y W w.val^3) ≤
      (2+(1+3*η)*expected W d)*μ.mean (fun w => tally Y W w.val^2) := by
  have e (i j : Fin n) :
      μ.mean (fun w => hit Y i w.val*hit Y j w.val*tally Y W w.val) ≤
        (2+(1+3*η)*expected W d)*μ.mean (fun w => hit Y i w.val*hit Y j w.val) := by
    let V : Finset (Fin n) := {i,j}
    have c : V.card ≤ 2 := (card_insert_le i {j}).trans (by simp)
    have q : Queries (T ∪ V) (fun σ => hit Y i σ * hit Y j σ) := by
      intro σ τ u
      dsimp
      rw [a.probe subset_union_left (show i ∈ T ∪ V by simp [V]) σ τ u,
        a.probe subset_union_left (show j ∈ T ∪ V by simp [V]) σ τ u]
    apply (a.weighted h hw (V:=V) (by omega) q (fun _ => mul_nonneg (bit_pos _) (bit_pos _))).trans
    exact mul_le_mul_of_nonneg_right (add_le_add_left (by exact_mod_cast c) _)
      (μ.lower _ _ (fun _ _ => mul_nonneg (bit_pos _) (bit_pos _)))
  have l := square_linear μ Y W (tally Y W)
  have r := square_linear μ Y W (fun _ => 1)
  simp only [mul_one] at r
  simp only [show (3:ℕ) = 2+1 by rfl, pow_succ _ 2]
  rw [l,r,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => e i j

end Diameter250.Initial
