import Six.WalkOrdCost

/-!
Training cost at the shorter range of powers. See paper.tex, lines 2199–2231,
2246–2250 and 3126–3149. We use the actual multiplier a in the two-power
difference, which allows a to be smaller than the degree n. The same radius
estimate applies to both choices of the tolerance in the coset reading.
-/

noncomputable section
namespace Six.WalkTrainCost
open Finset Real Babai.Alt Diameter250 WalkAverage WalkState RouteCoset WalkDecode WalkMasks

variable {n k a : ℕ} {u w r : A n} {z : OnAlt.Vector n k}
  {ord : Ordinary (A n)} {s t v : ℝ} {p : Draw (A n)}

/-- A nonzero difference uses only the first 10000 a powers. -/
theorem difference (u : A n) (ha : 0 < a) (ha' : a ≤ n)
    {ij : J × J} (h : ij ∈ pairs.I) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 10000*a ∧ a ∣ l ∧ (diff u a ij = u^l ∨ diff u a ij = (u^l)⁻¹) := by
  rcases ha'.eq_or_lt with he | _
  · subst a
    exact WalkMasks.difference (n := n) u ha le_rfl h
  have hj : ij.1.val ≠ ij.2.val := fun he => (mem_offDiag.mp h).2.2 (Fin.ext he)
  have hpow (i j : J) (hij : i.val < j.val) :
      1 ≤ (j.val - i.val)*a ∧ (j.val - i.val)*a ≤ 10000*a ∧
      (power u a i)⁻¹ * power u a j = u^((j.val-i.val)*a) := by
    refine ⟨Nat.mul_pos (Nat.sub_pos_of_lt hij) ha,
      Nat.mul_le_mul_right _ (by omega), ?_⟩
    rw [power,power,inv_mul_eq_iff_eq_mul,← pow_add,← add_mul,Nat.add_sub_of_le hij.le]
  rcases lt_or_gt_of_ne hj with hij|hij
  · obtain ⟨h1,h2,h3⟩ := hpow ij.1 ij.2 hij
    exact ⟨_,h1,h2,dvd_mul_left _ _,Or.inl h3⟩
  · obtain ⟨h1,h2,h3⟩ := hpow ij.2 ij.1 hij
    exact ⟨_,h1,h2,dvd_mul_left _ _,Or.inr (by rw [← h3,diff,mul_inv_rev,inv_inv])⟩

theorem power_tiny
    (hu : ∀ l : ℕ, 0 < l → l ≤ 10000*a →
      WalkStabiliser.len (metric z ord) (u^l) ≤ v/10^80)
    (hv : 0 < v) (_ha' : a ≤ n) (i : J) :
    WalkStabiliser.len (metric z ord) (power u a i) ≤ v/10^80 := by
  unfold power
  by_cases h : i.val * a = 0
  · rw [h,pow_zero]
    exact (WalkStabiliser.mem_ball _).mp (WalkStabiliser.ball_one _ (by positivity))
  exact hu _ (Nat.pos_of_ne_zero h) (Nat.mul_le_mul_right _ (by omega))

theorem cost_right
    (hu : ∀ l : ℕ, 0 < l → l ≤ 10000*a →
      WalkStabiliser.len (metric z ord) (u^l) ≤ v/10^80)
    (hp : Tiny z ord p v) (hv : 0 < v)
    (ha' : a ≤ n) (hs : v / 10^70 ≤ s) (hst : s ≤ t)
    {x Q : A n} (hx : x ∈ WalkBuild.ball z ord t) (hQ : Q ∈ p.I) (i : J) :
    TraceFinal.D z (power u a i * x * Q⁻¹) ≤ t + t/1000000 := by
  have h1 := cost (power_tiny hu hv ha' i)
  have h2 := cost (hp Q hQ)
  have h3 := cost ((WalkStabiliser.mem_ball (metric z ord)).mp hx)
  refine (TraceFinal.D_mul z (power u a i * x) Q⁻¹).trans ?_
  rw [TraceFinal.D_inv]
  linarith only [hv,h1,h2,h3,hs,hst,TraceFinal.D_mul z (power u a i) x]

set_option maxHeartbeats 250000 in
theorem energy (hu : ∀ l : ℕ, 0 < l → l ≤ 10000*a →
      WalkStabiliser.len (metric z ord) (u^l) ≤ v/10^80) (hp : Tiny z ord p v) (hv : 0 < v)
    (ha' : a ≤ n) (hs : v / 10^70 ≤ s) (hst : s ≤ t)
    (hr : r ∈ WalkBuild.ball z ord s) (w : A n) :
    let T := triples w r (WalkBuild.ball z ord s) (WalkBuild.ball z ord t)
    (draws p).avg (fun i => ∑ d ∈ T, TraceFinal.D z (output u a i d)^2) ≤
      radiusSq s t (1/20000) * (10001/10000) * (T.card : ℝ) := by
  let S := slice w (WalkBuild.ball z ord s) r
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs' : S.Nonempty := ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
  have ht : (WalkBuild.ball z ord t).Nonempty :=
    ⟨1,WalkStabiliser.ball_one _ (hs0.le.trans hst)⟩
  apply combine p S _ hs' ht (fun i d => TraceFinal.D z (output u a i d)^2)
    (fun _ _ => sq_nonneg _)
  intro Q hQ x hx d
  let F := fun y : A n × A n => y.1 * y.2
  let H := fun i : J => power u a i * x * Q⁻¹
  have hF (y : A n × A n) (hy : y ∈ d.I) : TraceFinal.D z (F y) ≤ s + t/1000000 := by
    change y ∈ p.I ×ˢ S at hy
    have hy' : y.2 ∈ WalkBuild.ball z ord s := (mem_slice.mp (mem_product.mp hy).2).1
    exact cost_left hp hv hs hst hy' (mem_product.mp hy).1
  have hH (i : J) (_ : i ∈ all.I) : TraceFinal.D z (H i) ≤ t + t/1000000 :=
    cost_right hu hp hv ha' hs hst hx hQ i
  have ho (y y' : A n × A n) (i j : J) :
      output u a (Q,y.1,y'.1,i,j) (y.2,y'.2,x) = (F y)⁻¹ * F y' * ((H i)⁻¹ * H j) := by
    simp only [output,record,F,H,diff,conjugate,mul_inv_rev,inv_inv,mul_assoc]
  simp only [ho]
  exact d.energy all (TraceFinal.copies (A n) k) F H (WithLp.toLp 2 z) hs0.le hst hF hH
set_option maxHeartbeats 240000 in
theorem bound (hu : ∀ l : ℕ, 0 < l → l ≤ 10000*a →
      WalkStabiliser.len (metric z ord) (u^l) ≤ v/10^80) (hp : Tiny z ord p v) (hv : 0 < v)
    (ha : 0 < a) (ha' : a ≤ n) (hs : v / 10^70 ≤ s) (hst : s ≤ t) {τ : ℝ} (hτ : 0.0004 ≤ τ)
    {i : Index (A n)} (hi : i ∈ (draws p).I) {d : Data n}
    (hd : d ∈ triples w r (WalkBuild.ball z ord s) (WalkBuild.ball z ord t)) :
    ord.L (output u a i d) ≤ ord.R * radiusSq s t τ := by
  change i ∈ p.I ×ˢ (p.I ×ˢ (p.I ×ˢ pairs.I)) at hi
  obtain ⟨hg,h⟩ := mem_product.mp hd
  obtain ⟨hh,hx⟩ := mem_product.mp h
  have h1 := WalkOrdCost.length ((WalkStabiliser.mem_ball (metric z ord)).mp (mem_slice.mp hg).1)
  have h2 := WalkOrdCost.length ((WalkStabiliser.mem_ball (metric z ord)).mp (mem_slice.mp hh).1)
  have h3 := WalkOrdCost.length ((WalkStabiliser.mem_ball (metric z ord)).mp hx)
  obtain ⟨hq,h⟩ := mem_product.mp hi
  obtain ⟨hy,h⟩ := mem_product.mp h
  obtain ⟨hz,hij⟩ := mem_product.mp h
  have h4 := WalkOrdCost.length (hp _ hq)
  have h5 := WalkOrdCost.length (hp _ hy)
  have h6 := WalkOrdCost.length (hp _ hz)
  have h7 : ord.L (diff u a i.2.2.2) ≤ ord.R * (v / 10^80)^2 := by
    obtain ⟨l,h1,h2,_,he|he⟩ := difference (n := n) u ha ha' hij
    · rw [he]; exact WalkOrdCost.length (hu l h1 h2)
    · rw [he,ord.inv]; exact WalkOrdCost.length (hu l h1 h2)
  have hs' : 0 ≤ s := le_trans (by positivity) hs
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hs.trans hst) 2)
    ord.pos.le
  have hst' := mul_nonneg ord.pos.le (mul_nonneg hs' (hs'.trans hst))
  refine (WalkOrdCost.word ord i.1 i.2.1 i.2.2.1 (diff u a i.2.2.2) d.1 d.2.1 d.2.2).trans ?_
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ (sq_nonneg t)) ord.pos.le
  unfold radiusSq
  linarith only [h1,h2,h3,h4,h5,h6,h7,he,ht,hst',mul_nonneg ord.pos.le (sq_nonneg v)]


end Six.WalkTrainCost
