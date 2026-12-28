import Six.Assembly
import Six.NestSeed
import Six.Promotion

/-!
# The fixed-letter stop with the combined length

At the stop in paper.tex 3230–3241 we need the ordinary word length as
well as the displacement.  Apply the same selection of conjugators as
at lines 3180–3199.  The extra term in their mean square cost is at
most one because every seed word has length at most the ordinary scale.
-/

noncomputable section
open Equiv Real GroupDiameter Vtlean.NonVN Babai.Alt Babai.Alt.Nest Diameter250

namespace Six.BlockStopWord
open OnAlt TraceFinal RouteExitTuple OrbitStart WalkState WalkStabiliser

variable {n k : ℕ} {S : Finset (A n)} {V : Law (A n)}
  {g a : A n} {z : OnAlt.Vector n k} {s : ℝ}

def combined (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (w : Perm (Fin n)) : ℝ := by
  classical
  exact if h : w ∈ alternatingGroup (Fin n) then
    len (metric z ord) (⟨w,h⟩ : A n) else 0

lemma combined_val (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (x : A n) :
    combined z ord x.val = len (metric z ord) x := by
  simp [combined,x.property]

lemma cost (z : OnAlt.Vector n k) (ord : Ordinary (A n)) :
    NestPower.Cost (alternatingGroup (Fin n)) (combined z ord) where
  one := by
    change combined z ord (1 : A n).val = 0
    rw [combined_val]
    change max (D z 1) (√(ord.L 1 / ord.R)) = 0
    simp [D,ord.unit]
  inv := by
    intro x hx
    let u : A n := ⟨x,hx⟩
    change combined z ord (u⁻¹).val ≤ combined z ord u.val
    rw [combined_val,combined_val,len,TraceQuotients.ell_inv _ _ _ (metric z ord).inv]
    exact le_rfl
  mul := by
    intro x y hx hy
    let u : A n := ⟨x,hx⟩
    let v : A n := ⟨y,hy⟩
    change combined z ord (u*v).val ≤ combined z ord u.val + combined z ord v.val
    rw [combined_val,combined_val,combined_val]
    exact len_mul (metric z ord) le_rfl le_rfl

lemma quadratic (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V g z) :
    (∑ i : ↥V.support, weights (asMean V) i *
      combined z (ordinary hn gen) i.val.val ^ 2) ≤ 5 := by
  have bound (i : ↥V.support) :
      combined z (ordinary hn gen) i.val.val ^ 2 ≤
        NestSeed.displacement z i.val.val ^ 2 + 1 := by
    have short : OnAlt.length S i.val ≤ (n:ℝ)^(1.626:ℝ) :=
      ((OnAlt.length_iff gen (by positivity)).mpr
        (seed.law.short _ (Law.mem_support.mp i.property))).trans
        (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
    have hq : √(OnAlt.length S i.val / (n:ℝ)^(1.626:ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨zero_le_one, by rw [one_pow]; exact (div_le_one (ordinary hn gen).pos).mpr short⟩
    rw [combined_val, NestSeed.disp_val]
    change (max (D z i.val) (√(OnAlt.length S i.val / (n:ℝ)^(1.626:ℝ))))^2 ≤ _
    rcases le_total (D z i.val) (√(OnAlt.length S i.val / (n:ℝ)^(1.626:ℝ))) with h|h
    · rw [max_eq_right h]
      exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2).trans
        (by nlinarith only [sq_nonneg (D z i.val)])
    rw [max_eq_left h]
    exact le_add_of_nonneg_right zero_le_one
  refine (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (bound i) (weights_pos (asMean V) i))).trans ?_
  simp only [mul_add, mul_one, Finset.sum_add_distrib, weights_total]
  linarith only [NestSeed.quadratic seed]

theorem late_fixed (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V g z) (hs : 10 ≤ s) (hs' : s ≤ (n:ℝ)^(0.71072:ℝ))
    (ha : len (metric z (ordinary hn gen)) a ≤ s)
    (hne : a ≠ 1) (hf : (n:ℝ)^(0.524:ℝ) ≤ NestSquare.fixed a.val) :
    ∃ w : A n, len (metric z (ordinary hn gen)) w ≤ s * (n:ℝ)^(0.47601:ℝ) ∧
      (n:ℝ)^(0.52398:ℝ) ≤ NestSquare.fixed w.val ∧
      NestSquare.fixed (w.val ^ 2) < (n:ℝ)^(0.809:ℝ) := by
  have hs0 : 0 < s := by linarith only [hs]
  have hlog : log s / log n ≤ 0.71072 + 0.00002 := by
    rw [div_le_iff₀ hn.plus]
    have h := log_le_log hs0 hs'
    rw [log_rpow hn.pos] at h
    linarith only [h,hn.plus]
  have move (x : Perm (Fin n)) (hx : x ∈ alternatingGroup (Fin n))
      (hc : combined z (ordinary hn gen) x ≤ 16 * (n:ℝ)^NestExponents.surcharge 0.524 * s)
      (hne' : x ≠ 1) : NestSquare.fixed x ≤ 3/4 * (n:ℝ) := by
    apply NestSeed.movement hn seed (by linarith only [hs] : 1 ≤ s) hlog
      (by norm_num) (ρ := 0.524) le_rfl x hx _ hne'
    let y : A n := ⟨x,hx⟩
    have le : NestSeed.displacement z x ≤ combined z (ordinary hn gen) x := by
      change NestSeed.displacement z y.val ≤ combined z (ordinary hn gen) y.val
      rw [NestSeed.disp_val,combined_val]
      exact le_max_left _ _
    exact (le.trans hc).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hs0.le (one_le_rpow hn.one.le (by norm_num))) (by positivity))
  obtain ⟨w,hw,hc,hf',hsq⟩ := NestChoice.late
    (g := fun i : ↥V.support => i.val.val) (a := a.val) (ρ := 0.524) (R := s)
    (cost z (ordinary hn gen))
    (by rw [Fintype.card_fin]; exact NestWords.room hn.toLarge (by norm_num))
    (by rw [Fintype.card_fin]; linarith only [hn.long]) hs0
    (weights_pos (asMean V)) (weights_total (asMean V))
    (by rw [Fintype.card_fin]; exact NestSeed.marginals hn seed)
    (fun i _ => i.val.property)
    ((quadratic hn gen seed).trans (by nlinarith only [hs])) le_rfl
    (by rw [Fintype.card_fin]; exact move)
    a.property (by rw [combined_val]; exact ha) (fun e => hne (Subtype.ext e))
    (by rw [Fintype.card_fin]; exact hf)
  rw [Fintype.card_fin] at hc hf' hsq
  let b : A n := ⟨w,hw⟩
  refine ⟨b,?_,?_,hsq⟩
  · rw [← combined_val]
    apply hc.trans_eq
    rw [mul_comm, show NestExponents.surcharge 0.524 + 0.00001 = 0.47601 by
      norm_num [NestExponents.surcharge]]
  · rw [show (min 0.524 0.6156 - 0.00002 : ℝ) = 0.52398 by norm_num] at hf'
    exact hf'

end Six.BlockStopWord
#print axioms Six.BlockStopWord.late_fixed
