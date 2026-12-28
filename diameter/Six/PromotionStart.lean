import Six.Assembly

/-! The first promotion state of paper.tex, lines 1442–1449. Symmetrising
the opening law preserves its relative tuple accuracy, its radius in ordinary
length and its mean squared displacement on the chosen vector. -/
noncomputable section
namespace Six.PromotionStart
open Real Babai.Alt Diameter250 OnAlt TraceFinal RouteExitKernel

theorem moving_mass {G : Type*} [Group G] (V : Law G) (b : G) :
    (BuildWalk.moving V).mass b = (V.mass b + V.mass b⁻¹) / 2 := by
  rw [BuildWalk.moving, BuildWalk.half_mass]
  have h := Law.mass_map_of_injective V (f := fun u => u⁻¹) inv_injective b⁻¹
  rw [inv_inv] at h
  rw [h]

/-- The inverse walk exchanges the two tuple indices, so averaging it
with the original walk preserves the pointwise relative error. -/
theorem moving_mixes {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    {V : Law G} {ε : ℝ} (h : (RandomPrefix.asMean V).Mixes X ε) :
    (RandomPrefix.asMean (BuildWalk.moving V)).Mixes X ε := by
  classical
  apply Babai.Law.mixes_iff.mpr
  intro x y
  let p (u v : X) := V.ex fun g => if g • u = v then 1 else 0
  let q := (Fintype.card X : ℝ)⁻¹
  have bounds (u v : X) : -(ε*q) ≤ p u v - q ∧ p u v - q ≤ ε*q :=
    abs_le.mp (Babai.Law.mixes_iff.mp h u v)
  change |(BuildWalk.moving V).ex (fun g => if g • x = y then 1 else 0) - q| ≤ ε*q
  rw [BuildWalk.moving_ex]
  have he : (fun g : G => if g⁻¹ • x = y then (1:ℝ) else 0) =
      (fun g : G => if g • y = x then (1:ℝ) else 0) := by
    funext g
    simp only [inv_smul_eq_iff, eq_comm (a := x)]
  rw [he]
  change |(p x y + p y x) / 2 - q| ≤ ε*q
  exact abs_le.mpr ⟨by linarith only [(bounds x y).1, (bounds y x).1],
    by linarith only [(bounds x y).2, (bounds y x).2]⟩

variable {n k : ℕ} {S : Finset (A n)} {V : Law (A n)} {g : A n}
  {z : OnAlt.Vector n k}

theorem moving_energy (z : OnAlt.Vector n k) (V : Law (A n)) :
    Energy z (BuildWalk.moving V) = Energy z V := by
  rw [RouteExitEnergy.energy_expectation, RouteExitEnergy.energy_expectation,
    BuildWalk.moving_ex]
  simp only [D_inv]
  ring

theorem start_error (hn : Room n) (t : ℕ) :
    precision n t ≤ (n:ℝ)^(-0.105*(t:ℝ)) := by
  rw [precision, ← Real.rpow_natCast (n:ℝ), ← Real.rpow_neg hn.pos.le]
  apply rpow_le_rpow_of_exponent_le hn.one.le
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) t]

theorem law (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (h : SeedData S V g z) :
    let ord := ordinary hn gen
    let r := exp (√(log (n:ℝ)))
    let t := start n
    ∃ μ : Law (A n), (∀ b, μ.mass b⁻¹ = μ.mass b) ∧
      (∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R * r^2) ∧
      Energy z μ ≤ (0.999*r)^2 ∧
      (RandomPrefix.asMean μ).Mixes (Tuples n t) ((n:ℝ)^(-0.105*(t:ℝ))) := by
  let r := exp (√(log (n:ℝ)))
  have hr : 3 ≤ r := by
    have hs : 2 ≤ √(log (n:ℝ)) := Real.le_sqrt_of_sq_le (by linarith only [hn.long])
    exact le_trans (by linarith only [hs]) (Real.add_one_le_exp _)
  have hshort (b : A n) (hb : V.mass b ≠ 0) :
      OnAlt.length S b ≤ (n:ℝ)^(1.626:ℝ) * r^2 := by
    refine ((length_iff gen (by positivity)).mpr (h.law.short b hb)).trans ?_
    refine (rpow_le_rpow_of_exponent_le hn.one.le (by norm_num :
      (11185/10000:ℝ) ≤ 1.626)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hr]))
  refine ⟨BuildWalk.moving V, ?_, ?_, ?_, ?_⟩
  · intro b
    rw [moving_mass, moving_mass, inv_inv, add_comm]
  · intro b hb
    change OnAlt.length S b ≤ (n:ℝ)^(1.626:ℝ) * r^2
    by_cases h0 : V.mass b = 0
    · rw [← length_inv gen b]
      apply hshort
      intro hinv
      exact hb (by rw [moving_mass, h0, hinv]; norm_num)
    exact hshort b h0
  · rw [moving_energy]
    change Energy z V ≤ (0.999*r)^2
    exact h.energy.trans ((by norm_num : (4:ℝ) ≤ 2^2).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [hr]) 2))
  · exact (moving_mixes (V := V) (X := Tuples n (start n)) (ε := precision n (start n))
      h.law.precise).weaken (start_error hn _)

end Six.PromotionStart
