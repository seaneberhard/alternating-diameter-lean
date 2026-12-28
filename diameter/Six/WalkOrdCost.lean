import Six.WalkMasks

/-! The ordinary length side of the mask selection. Paper.tex lines
2224–2228. -/
noncomputable section
namespace Six.WalkOrdCost
open Finset Real Babai.Alt Diameter250 WalkAverage WalkState RouteCoset WalkDecode WalkMasks
variable {n k a : ℕ} {u w r : A n} {z : OnAlt.Vector n k}
  {ord : Ordinary (A n)} {s t v : ℝ} {p : Draw (A n)}

theorem length {g : A n} (h : WalkStabiliser.len (metric z ord) g ≤ s) :
    ord.L g ≤ ord.R * s^2 := by
  have e : √(ord.L g / ord.R) ≤ s := (le_max_right _ _).trans h
  rw [mul_comm,← div_le_iff₀ ord.pos]
  exact (sqrt_le_iff.mp e).2

theorem word (ord : Ordinary (A n)) (Q Y Z U g h x : A n) :
    ord.L (record (Y⁻¹ * Z) Q U (g,h,x)) ≤
      ord.L g + ord.L Y + ord.L Z + ord.L h + 2 * ord.L Q + ord.L U + 2 * ord.L x := by
  simp only [record,conjugate]
  have h1 := ord.sub (g⁻¹ * (Y⁻¹ * Z) * h * Q * (x⁻¹ * U * x)) Q⁻¹
  have h2 := ord.sub (g⁻¹ * (Y⁻¹ * Z) * h * Q) (x⁻¹ * U * x)
  have h3 := ord.sub (g⁻¹ * (Y⁻¹ * Z) * h) Q
  have h4 := ord.sub (g⁻¹ * (Y⁻¹ * Z)) h
  have h5 := ord.sub g⁻¹ (Y⁻¹ * Z)
  have h6 := ord.sub Y⁻¹ Z
  have h7 := ord.sub (x⁻¹ * U) x
  have h8 := ord.sub x⁻¹ U
  rw [ord.inv] at h1 h5 h6 h8
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8]


set_option maxHeartbeats 240000 in
theorem bound (hu : WalkBuild.Small z ord u v) (hp : Tiny z ord p v) (hv : 0 < v)
    (ha : 0 < a) (ha' : a ≤ n) (hs : v / 10^70 ≤ s) (hst : s ≤ t)
    {i : Index (A n)} (hi : i ∈ (draws p).I) {d : Data n}
    (hd : d ∈ triples w r (WalkBuild.ball z ord s) (WalkBuild.ball z ord t)) :
    ord.L (output u a i d) ≤ ord.R * radiusSq s t 0.01 := by
  change i ∈ p.I ×ˢ (p.I ×ˢ (p.I ×ˢ pairs.I)) at hi
  obtain ⟨hg,h⟩ := mem_product.mp hd
  obtain ⟨hh,hx⟩ := mem_product.mp h
  have h1 := length ((WalkStabiliser.mem_ball (metric z ord)).mp (mem_slice.mp hg).1)
  have h2 := length ((WalkStabiliser.mem_ball (metric z ord)).mp (mem_slice.mp hh).1)
  have h3 := length ((WalkStabiliser.mem_ball (metric z ord)).mp hx)
  obtain ⟨hq,h⟩ := mem_product.mp hi
  obtain ⟨hy,h⟩ := mem_product.mp h
  obtain ⟨hz,hij⟩ := mem_product.mp h
  have h4 := length (hp _ hq)
  have h5 := length (hp _ hy)
  have h6 := length (hp _ hz)
  have h7 : ord.L (diff u a i.2.2.2) ≤ ord.R * (v / 10^80)^2 := by
    obtain ⟨l,h1,h2,_,he|he⟩ := difference u ha ha' hij
    · rw [he]; exact length (hu l h1 h2)
    · rw [he,ord.inv]; exact length (hu l h1 h2)
  have hs' : 0 ≤ s := le_trans (by positivity) hs
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hs.trans hst) 2)
    ord.pos.le
  have hst' := mul_nonneg ord.pos.le (mul_nonneg hs' (hs'.trans hst))
  refine (word ord i.1 i.2.1 i.2.2.1 (diff u a i.2.2.2) d.1 d.2.1 d.2.2).trans ?_
  unfold radiusSq
  linarith only [h1,h2,h3,h4,h5,h6,h7,he,hst',mul_nonneg ord.pos.le (sq_nonneg v)]

/-- It suffices to predict each eligible letter with high probability
for independent second and third mask values, keeping the first value
and the two distinct power indices fixed. -/
def Predict (p : Draw (A n)) (w r u : A n) (a : ℕ) (S T : Finset (A n)) : Prop :=
  ∃ (tests : A n → Tests n) (E : Finset (Fin n)), 9*n ≤ 10*E.card ∧
    ∀ d ∈ triples w r S T, ∀ x ∈ E, ∀ ij ∈ pairs.I, ∀ Y : A n,
      let U := diff u a ij
      p.avg (fun Q => p.avg (fun Z => if x ∈ CycleRead.letters
        (tests U).first (tests U).second (masks r (Y⁻¹*Z) Q) (convert r U d)
        then 0 else 1)) ≤ 2/1000000

theorem build (hu : WalkBuild.Small z ord u v) (hp : Tiny z ord p v) (hv : 0 < v)
    (ha : 0 < a) (ha' : a ≤ n)
    (pred : ∀ {s t : ℝ}, v / 10^70 ≤ s → s ≤ t → t ≤ 100*v →
       ∀ r ∈ WalkBuild.ball z ord s,
        Predict p w r u a (WalkBuild.ball z ord s) (WalkBuild.ball z ord t)) :
    WalkBuild.Samples z ord u w v := by
  intro s t hs hst ht r hr _
  obtain ⟨tests,E,many,h⟩ := pred hs hst ht r hr
  refine ⟨Index (A n), (draws p).I, (draws p).μ, (draws p).nn, (draws p).mass,
    (fun i => i.2.1⁻¹ * i.2.2.1), (fun i => i.1), (fun i => diff u a i.2.2.2), ?_,
    (fun i => tests (diff u a i.2.2.2)), E, many, ?_, ?_, ?_⟩
  · intro i hi
    change i ∈ p.I ×ˢ (p.I ×ˢ (p.I ×ˢ pairs.I)) at hi
    obtain ⟨l,hl,hl',_,he⟩ := difference u ha ha'
      (mem_product.mp (mem_product.mp (mem_product.mp hi).2).2).2
    exact ⟨l,hl,hl',he⟩
  · intro d hd x hx
    exact fail p (fun i => let U := diff u a i.2.2.2
      if x ∈ CycleRead.letters (tests U).first (tests U).second
        (masks r (i.2.1⁻¹ * i.2.2.1) i.1) (convert r U d) then 0 else 1)
      (h d hd x hx)
  · exact fun _ hi _ hd => bound hu hp hv ha ha' hs hst hi hd
  · exact WalkMasks.energy hu hp hv ha' hs hst hr w

end Six.WalkOrdCost
