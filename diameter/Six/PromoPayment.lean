import Six.PromoBatch
import Six.MomentPayment

/-! A single predictor and report budget suffice for all the layers of a
training row. Paper.tex lines 1506–1515, 3076 and 3148–3151. -/

noncomputable section
open Real Finset Babai Babai.Alt Diameter250 Vtlean.NonVN
open Six.MomentTraining Six.CostTrainRow
namespace Six.PromoPayment

variable {n k i j q N : ℕ} {b c s p out : ℝ} {usable : A n → Prop}
  {W E B C : Finset (A n)}

theorem tests (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0158:ℝ))
    (row : Valid b c s p out N) (F : Finset (Fin n))
    (many : (n:ℝ)^(499999/1000000:ℝ) ≤ F.card)
    (mask : Babai.Law E)
    (hm : mask.Mixes (Tuples n (2*i)) (MomentCheapRow.eps n k))
    {l : ℕ} (lo : k < l) (up : l ≤ ⌊c*k⌋₊)
    (ip : i = ⌊p*k⌋₊) (qz : q = ⌈z c p*k⌉₊) (jp : j = l-i-q)
    (cond : PromoPins.Condition mask i usable)
    (r : PromoBatch.Forecast W E F usable (W.card*(n:ℝ)^(-(c-p)*(k:ℝ))) (width n c p out)) :
    MomentPayment.tests W F mask i j k c p out := by
  obtain ⟨_,_,jk,test⟩ := MomentPayment.split hn hk row lo up ip qz jp
  obtain ⟨space,_,large⟩ := MomentPayment.room hn small
  have fit : F.card ≤ n := by simpa using F.card_le_univ
  have short : (k:ℝ) ≤ (n:ℝ)^(162/10000:ℝ) :=
    small.trans (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num))
  have sc := MomentRates.of_row row (MomentPayment.big hn hk) space short large fit many
    ip qz test (Nat.sub_add_cancel jk)
  exact fun P => ⟨PromoBatch.data sc mask hm cond (by omega : j ≤ n) r
    (by positivity) (by unfold width; positivity) P⟩

theorem layer (hn : Room n) (hk : start n ≤ k) (small : (k:ℝ) ≤ (n:ℝ)^(0.0158:ℝ))
    (row : Valid b c s p out N) (F : Finset (Fin n))
    (many : (n:ℝ)^(499999/1000000:ℝ) ≤ F.card)
    (μ : Babai.Law B) (mask : Babai.Law E)
    (mix : μ.Mixes (Tuples n k) (MomentCheapRow.eps n k))
    (hm : mask.Mixes (Tuples n (2*i)) (MomentCheapRow.eps n k))
    (hw : W.Nonempty) (len : ∀ v ∈ B, ∀ x ∈ W, v*x ∈ C)
    (sep : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' →
      (MomentGram.fixed (y'.val⁻¹ * y.val):ℝ) ≤ (n:ℝ)^(0.524:ℝ))
    (card : (n:ℝ)^((k:ℝ)/2) ≤ (W.card:ℝ))
    (ip : i = ⌊p*k⌋₊) (cond : PromoPins.Condition mask i usable)
    (r : PromoBatch.Forecast W E F usable (W.card*(n:ℝ)^(-(c-p)*(k:ℝ))) (width n c p out))
    {l : ℕ} (lo : k < l) (up : l ≤ ⌊c*k⌋₊) :
    OnLayer (μ.product (Babai.Law.uniform hw) len) l ((n:ℝ)^(-gamma c out*(k:ℝ))) :=
  MomentPayment.layer hn hk small row F many μ mask mix hm hw len sep card lo up ip rfl rfl
    (tests hn hk small row F many mask hm lo up ip rfl rfl cond r)

#print axioms layer

end Six.PromoPayment
