import Six.WalkSupply
import Six.BlockEntropy
import Six.WalkStabiliser
import Six.WalkPotentialLate

/-! The earlier blocks supply a long orbit list at every scale. The walk
index and the level are chosen from the actual chain, and the targets are
injective tuples in the peak class. See paper.tex lines 2808–2835, 3246. -/

noncomputable section
namespace Six.WalkChain

open Real Six.WalkCondition Six.WalkOrbit Six.WalkPotential
open Six.BlockNext Six.BlockGrid Six.WalkStabiliser

variable {G V : Type*} [Group G] [Fintype G] [DecidableEq G]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {n J : ℕ} {row : ℕ → Fin 4} {s β : ℕ → ℝ} {t : ℕ → ℕ → ℕ}
  [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
  {m : Metric G V} {μ : ℕ → G → ℝ} {F : Finset (Fin n)}

/-- The law μ b at the beginning of block b has positive square gram (μ b).
The trace input ranges only over powers that belong to that block. -/
structure History (n J : ℕ) [∀ k : ℕ, MulAction G (Fin k ↪ Fin n)]
    (m : Metric G V) (μ : ℕ → G → ℝ) (row : ℕ → Fin 4) (s β : ℕ → ℝ)
    (t : ℕ → ℕ → ℕ) : Prop where
  chain : BlockEntropy.Chain J row s β t
  law : ∀ b < J, IsLaw (μ b)
  cost : ∀ b < J, StepBound (meanOp m.ρ (gram (μ b))) m.z ((s b)^2 / d (row b))
  length : ∀ b < J, LengthBound m.L (gram (μ b)) (m.R * ((s b)^2 / d (row b)))
  trace : ∀ b < J, ∀ k, d (row b) ≤ k → k ≤ M (row b) →
    fixedTrace (Fin (t b k) ↪ Fin n) (power (gram (μ b)) k) ≤ 3/2


omit [DecidableEq G] in
/-- Choose one tuple with the longest list of images. -/
private theorem longest {k : ℕ} (m : Metric G V) (hk : 2*k ≤ F.card)
    {r : ℝ} (hr : 0 < r) :
    ∃ (w : Fin k ↪ Fin n) (T : Finset (Fin k ↪ Fin n)),
      T ⊆ orbit m w r ∧ T.Nonempty ∧ (∀ z ∈ T, ∀ i, z i ∈ F) ∧
      ∀ v, ((images (starts F k) (WalkStabiliser.ball m r) v).card : ℝ) ≤ exp (log T.card) := by
  let I := images (starts F k) (WalkStabiliser.ball m r)
  have hpos : 0 < (starts F k).card := by
    rw [starts, WalkCard.card_tuples_in]
    exact Nat.descFactorial_pos.mpr (by omega)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hpos
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ
    (fun v => (I v).card) ⟨u, Finset.mem_univ _⟩
  have hsu : (I u).Nonempty := by
    refine ⟨⟨u,hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,1,ball_one m hr.le,?_⟩⟩
    exact one_smul _ _
  have hsw := hsu.card_pos.trans_le (hw u (Finset.mem_univ _))
  let T := (I w).image (fun z => z.val)
  have hT : T.card = (I w).card := Finset.card_image_of_injective _ Subtype.val_injective
  have hT' : 0 < T.card := hsw.trans_eq hT.symm
  refine ⟨w,T,?_,Finset.card_pos.mp hT',?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr (Finset.mem_filter.mp ha).2
  · intro z hz
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp a.property).2
  · intro v
    rw [exp_log (by positivity),hT]
    exact Nat.cast_le.mpr (hw v (Finset.mem_univ _))

/-- The list estimate at every radius of a block after the initial 200.
In particular, the targets in this theorem can be used in the stabiliser
count without a separate list-size hypothesis. -/
theorem targets (h : History n J m μ row s β t) (hj : 200 ≤ J)
    (hL : 1000000 ≤ log (n : ℝ))
    (hF : (n : ℝ) ^ (499999 / 1000000 : ℝ) ≤ (F.card : ℝ))
    (hN : (t J (d (row J)) : ℝ) ≤ (n:ℝ) ^ (13/100:ℝ)) :
    ∀ x ∈ Set.Icc (-100 : ℝ) 0, ∃ (k : ℕ) (w : Fin k ↪ Fin n)
      (T : Finset (Fin k ↪ Fin n)),
      T ⊆ orbit m w (WalkSupply.radius (row J) (s J) x) ∧ T.Nonempty ∧
      (∀ z ∈ T, ∀ i, z i ∈ F) ∧
      0.447 * (t J (d (row J)) * log (n:ℝ)) *
        exp (a (row J) * (x - log (WalkVolume.factor (row J)))) -
        131072 * log (n:ℝ) ≤ log (T.card : ℝ) := by
  intro x hx
  let r := WalkSupply.radius (row J) (s J) x
  let R := BlockGrid.radius (s J) (row J)
  have hs := (h.chain.bounds J le_rfl).1
  have hr := WalkSupply.radius_pos (row J) hs x
  have hR : 0 < R := by simpa [WalkSupply.radius,R,BlockGrid.radius] using
    WalkSupply.radius_pos (row J) hs 0
  have hr₁ : exp (-100) * R ≤ r := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx.1) hR.le
  have hr₂ : r ≤ R := mul_le_of_le_one_right hR.le (exp_le_one_iff.mpr hx.2)

  obtain ⟨b,k,_,hb,_,hy,hys,_,ht,ht',hprice⟩ :=
    BlockEntropy.entropy_window h.chain hj hr₁ hr₂
  have hlev := (Nat.cast_le (α := ℝ) |>.mpr ht').trans hN
  have hsize := WalkThirtySix.two_mul_le_of_level hL hlev hF
  obtain ⟨w,T,hT,hne,hpeak,hmax⟩ := longest m hsize hr
  refine ⟨_,w,T,hT,hne,hpeak,?_⟩
  have hρ : ∀ g u : G, ∀ v : V, m.ρ (g*u) v = m.ρ g (m.ρ u v) := by
    intro g u v
    rw [map_mul]
    rfl
  have hsb := (h.chain.bounds b hb.le).1
  have hsys : s b * mesh k ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hsb).mp hys
  obtain ⟨hlo,hhi⟩ := trials_range (row b) (mesh k)
  have p : WalkSupply.Past (len m) F (row J) (s J) x (t J (d (row J))) (log T.card) :=
    { i := row b
      y := mesh k
      hy := hy
      t := t b (2 * trials (row b) (mesh k))
      ht := ht
      ht' := hlev
      μ := power (gram (μ b)) (trials (row b) (mesh k))
      law := power_law (gram_law (h.law b hb)) _
      trace := by rw [gram_power]; exact h.trace b hb _ hlo hhi
      mass := fun l _ => WalkPotentialLate.retained_powers m.ρ hρ (h.law b hb) hsb hy
        hsys (h.cost b hb) m.pos m.unit m.sub (h.length b hb) (fun _ => rfl) l
      price := hprice
      images_le := hmax }
  exact p.lower hL (BlockEntropy.minimumSize_pos.trans_le (h.chain.bounds J le_rfl).2)
    hs hF (TraceQuotients.ell_inv m.ρ m.z m.L m.inv)

end Six.WalkChain
