import Six.NestChoice
import Six.NestPass
import Six.OpeningData
import Six.CostBounds

/-!
# The fixed-letter step in the common Hilbert representation

Paper.tex lines 3180–3199. Retain the full tuple accuracy of the opening law.
The cost restriction is imposed at selection, using the same quadratic
bound for every candidate conjugator.
-/

noncomputable section
open Equiv Real GroupDiameter Vtlean.NonVN Babai.Alt Babai.Alt.Nest Diameter250

namespace Six.NestSeed
open OnAlt TraceFinal RouteExitTuple OrbitStart

variable {n k : ℕ} {S : Finset (A n)} {V : Law (A n)}
  {u a : A n} {z : OnAlt.Vector n k} {s σ ρ : ℝ}

def displacement (z : OnAlt.Vector n k) (w : Perm (Fin n)) : ℝ := by
  classical
  exact if h : w ∈ alternatingGroup (Fin n) then D z (⟨w,h⟩ : A n) else 0

lemma disp_val (z : OnAlt.Vector n k) (x : A n) : displacement z x.val = D z x := by
  simp [displacement,x.property]

lemma cost (z : OnAlt.Vector n k) :
    NestPower.Cost (alternatingGroup (Fin n)) (displacement z) where
  one := by
    change displacement z (1 : A n).val = 0
    rw [disp_val]
    simp [D]
  inv := by
    intro x hx
    let a : A n := ⟨x,hx⟩
    change displacement z (a⁻¹).val ≤ displacement z a.val
    rw [disp_val,disp_val,D_inv]
  mul := by
    intro x y hx hy
    let a : A n := ⟨x,hx⟩
    let b : A n := ⟨y,hy⟩
    change displacement z (a*b).val ≤ displacement z a.val + displacement z b.val
    rw [disp_val,disp_val,disp_val]
    exact D_mul z a b

lemma quadratic (seed : SeedData S V u z) :
    (∑ i : ↥V.support, weights (asMean V) i * displacement z i.val.val ^ 2) ≤ 4 := by
  have he := seed.energy
  rw [Energy,energy_eq] at he
  simp only [weights,disp_val]
  rw [Finset.sum_coe_sort V.support (fun x => (asMean V).weight x * D z x ^ 2), ← (asMean V).weighted (fun x => D z x ^ 2)]
  change V.ex (fun x => D z x ^ 2) ≤ 4
  rwa [V.ex_eq_sum_mass]

lemma marginals (hn : Room n) (seed : SeedData S V u z) :
    OrbitLaw.Marginals (weights (asMean V)) (fun i => i.val.val)
      ⌈10 * log (n:ℝ)⌉₊ ((n:ℝ)^(-0.005:ℝ)) := by
  have hprec : precision n (start n) ≤ (n:ℝ)^(-0.005:ℝ) := by
    rw [precision, Real.rpow_neg hn.pos.le]
    apply inv_anti₀ (by have := hn.pos; positivity)
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le hn.one.le
    have h : 1 ≤ (10*start n:ℕ) := by have := hn.start_low; omega
    linarith [Nat.one_le_cast (α:=ℝ) |>.mpr h]
  have hμ : (asMean V).Mixes (Tuples n (start n)) (precision n (start n)) := seed.law.precise
  exact OrbitStart.marginals (asMean V) (hn.toLarge.room le_rfl)
    (hμ.weaken hprec) (NestPass.level_ready hn.toLarge)

lemma movement (hn : Room n) (seed : SeedData S V u z)
    (hs : 1 ≤ s) (hlog : log s / log n ≤ σ + 0.00002) (hσ : σ ≤ 2.011)
    (hρ : 0.524 ≤ ρ) (x : Perm (Fin n)) (hx : x ∈ alternatingGroup (Fin n))
    (hc : displacement z x ≤ 16 * (n:ℝ) ^ NestExponents.surcharge ρ * (s * (n:ℝ)^(0.002:ℝ)))
    (hne : x ≠ 1) : NestSquare.fixed x ≤ 3/4 * (n:ℝ) := by
  have np := hn.pos
  have sp : 0 < s := zero_lt_one.trans_le hs
  have hsu : s ≤ (n:ℝ)^(σ+0.00002) := by
    rw [← log_le_log_iff sp (by positivity), log_rpow np]
    exact (div_le_iff₀ hn.plus).mp hlog
  have hm : 16 ≤ (n:ℝ)^(0.01:ℝ) := by
    rw [rpow_def_of_pos np]
    exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
  have hf : NestExponents.surcharge ρ ≤ 0.476 := by
    unfold NestExponents.surcharge
    split <;> linarith
  let y : A n := ⟨x,hx⟩
  have hy : D z y ≤ (n:ℝ)^(2.58:ℝ) := by
    rw [← disp_val]
    apply hc.trans
    calc
      _ ≤ (n:ℝ)^(0.01:ℝ) * (n:ℝ)^NestExponents.surcharge ρ *
          ((n:ℝ)^(σ+0.00002) * (n:ℝ)^(0.002:ℝ)) := by gcongr
      _ ≤ _ := by
        rw [← rpow_add np, ← rpow_add np, ← rpow_add np]
        exact rpow_le_rpow_of_exponent_le hn.one.le (by linarith)
  have moved' : n < 4 * (moved y).card :=
    seed.moves y (fun e => hne (congrArg Subtype.val e)) hy
  have cnt : 4 * (fixed y).card ≤ 3 * n := by have := fixed_count y; omega
  change NestSquare.fixed y.val ≤ _
  rw [NestWords.fixed_val]
  linarith only [show 4 * ((fixed y).card:ℝ) ≤ 3 * n by exact_mod_cast cnt]

theorem late_fixed (hn : Room n) (seed : SeedData S V u z)
    (hs : 1 ≤ s) (hlog : log s / log n ≤ σ + 0.00002) (hσ : σ ≤ 2.011)
    (hρ : 0.524 ≤ ρ) (ha : D z a ≤ s * (n:ℝ)^(0.002:ℝ))
    (hne : a ≠ 1) (hf : (n:ℝ)^ρ ≤ NestSquare.fixed a.val) :
    ∃ w : A n, D z w ≤ s * (n:ℝ)^(0.002 + CostBounds.fee ρ + 0.00001) ∧
      (n:ℝ)^(min ρ 0.6156 - 0.00002) ≤ NestSquare.fixed w.val ∧
      NestSquare.fixed (w.val ^ 2) < (n:ℝ)^(0.809:ℝ) := by
  have np := hn.pos
  let R := s * (n:ℝ)^(0.002:ℝ)
  have hr : 10 ≤ R := by
    have lower : 10 ≤ (n:ℝ)^(0.002:ℝ) := by
      rw [rpow_def_of_pos np]
      exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
    exact lower.trans (le_mul_of_one_le_left (by positivity) hs)
  obtain ⟨w,hw,hc,hf',hsq⟩ := NestChoice.late
    (g := fun i : ↥V.support => i.val.val) (a := a.val) (ρ := ρ) (R := R) (cost z)
    (by rw [Fintype.card_fin]; exact NestWords.room hn.toLarge (by norm_num))
    (by rw [Fintype.card_fin]; linarith only [hn.long]) (by linarith only [hr])
    (weights_pos (asMean V)) (weights_total (asMean V))
    (by rw [Fintype.card_fin]; exact marginals hn seed)
    (fun i _ => i.val.property)
    ((quadratic seed).trans (by nlinarith only [hr])) hρ
    (by rw [Fintype.card_fin]; exact movement hn seed hs hlog hσ hρ)
    a.property (by rw [disp_val]; exact ha) (fun e => hne (Subtype.ext e))
    (by rw [Fintype.card_fin]; exact hf)
  rw [Fintype.card_fin] at hc hf' hsq
  let b : A n := ⟨w,hw⟩
  refine ⟨b,?_,hf',hsq⟩
  rw [← disp_val]
  apply hc.trans_eq
  unfold R CostBounds.fee NestExponents.surcharge
  rw [rpow_add np, rpow_add np, rpow_add np]
  ring

end Six.NestSeed
#print axioms Six.NestSeed.late_fixed
