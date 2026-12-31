import Formation.Step40

/-!
# Tuple estimates and training

Adapted from Adam Thomas’s diameter proof, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the source hashes.
-/

section
/- Six/TrainingRows.lean -/
/-! Iterate the training rows with actual laws, short-conjugates.tex,
lines 3102–3159 and 3230–3241. Only the one-row implication is left as
a hypothesis. The last applicable row pays for its own radius increase. -/

noncomputable section
open Real GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
open CostTrainRow (Row)

variable {n j : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {q : State} {v : CostTrain.Column}

/-- The growth alternative at the current state and threshold. -/
def Gain (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n))
    (q : State) (v : CostTrain.Column) : Prop :=
  ∃ t : State, Good z ord t ∧ 2 ≤ t.r/q.r ∧ t.r/q.r ≤ M₀ ∧ q.k ≤ t.k ∧
    t.r/q.r ≤ (t.U/q.U)^((v.G:ℝ)/100) * (t.k/q.k)^((v.H:ℝ)/10)

/-- The input and output laws of a single training row. Every floor uses
the original tuple size t, even when the input law has a higher level. -/
def RowStep (P : State → CostTrain.Column → Prop) (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) : Prop :=
  ∀ q : State, Good z ord q → q.U < (n:ℝ)^(0.0241:ℝ) → q.k ≤ q.U →
    M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) → ¬ Fixed z ord q.r →
    ∀ v, CostTrain.Selected n q v → P q v →
    ∀ b ∈ CostTrain.tests v, CostTrain.Valid v b →
    ∀ t : ℕ, q.k = (t:ℝ) →
    ∀ μ, Accurate z ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ μ →
      Gain z ord q v ∨
      ∃ ν, Accurate z ord (((b.out:ℝ)/100)*q.r) ⌊((b.c:ℝ)/1000)*t⌋₊ ν


theorem Accurate.enlarge {μ : Law (A n)} {r s : ℝ} {t : ℕ}
    (acc : Accurate z ord r t μ) (hr : 0 ≤ r) (le : r ≤ s) : Accurate z ord s t μ := by
  obtain ⟨sym, short, cost, mix⟩ := acc
  refine ⟨sym, fun b hb => (short b hb).trans ?_, cost.trans ?_, mix⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr le 2) ord.pos.le
  · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left le (by norm_num)) 2

/-- The list of input and output pairs is a chain even when the final
entry is omitted. Using a Boolean check here keeps the induction independent
of the particular values of the middle entries. -/
private def joins (last : ℕ) : ℕ → ℕ → List Row → Bool
  | s, b, [] => decide (s = last ∧ b = 1305)
  | s, b, r :: rs => decide (s = r.s ∧ b = r.b) && joins last r.out r.c rs

private def lastScale (v : CostTrain.Column) : ℕ := if v.H < 140 then 861 else 1600

private theorem chains : CostTrain.available.all (fun v =>
    joins (lastScale v) 300 1000 (CostTrain.tests v) &&
    decide (81 ≤ v.H ∧ v.H ≤ 81)) = true := by
  decide +kernel

private theorem chain (hv : v ∈ CostTrain.available) :
    joins (lastScale v) 300 1000 (CostTrain.tests v) = true ∧
    81 ≤ v.H ∧ v.H ≤ 81 := by
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using
    List.all_eq_true.mp chains v hv

private def AtRow (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n))
    (q : State) (t s b : ℕ) : Prop :=
  ∃ μ, Accurate z ord (((s:ℝ)/100) * q.r) ⌊((b:ℝ)/1000)*t⌋₊ μ

private theorem iterate {t : ℕ}
    (go : ∀ b ∈ CostTrain.tests v, AtRow z ord q t b.s b.b →
      Gain z ord q v ∨ AtRow z ord q t b.out b.c)
    (rs : List Row) {s k : ℕ} (inside : ∀ r ∈ rs, r ∈ CostTrain.tests v)
    (hchain : joins (lastScale v) s k rs = true) (current : AtRow z ord q t s k) :
    Gain z ord q v ∨ AtRow z ord q t (lastScale v) 1305 := by
  induction rs generalizing s k with
  | nil =>
    rw [joins] at hchain
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true hchain
    exact Or.inr current
  | cons b rs ih =>
    rw [joins, Bool.and_eq_true] at hchain
    obtain ⟨hs, hk⟩ := of_decide_eq_true hchain.1
    rw [hs,hk] at current
    rcases go b (inside b (by simp)) current with gain | next
    · exact Or.inl gain
    · exact ih (fun r hr => inside r (List.mem_cons_of_mem b hr)) hchain.2 next

/-- The factor 1.30499 includes the entire loss on rounding the tuple size. -/
theorem level_floor (hn : Room n) {t : ℕ} (lo : start n ≤ t)
    (up : (t:ℝ) ≤ (n:ℝ)^(0.0241:ℝ)) :
    let k := ⌊(1.305:ℝ) * t⌋₊
    t ≤ k ∧ k ≤ n ∧ 1.30499 * (t:ℝ) ≤ (k:ℝ) := by
  have hL : 100000 ≤ log (n:ℝ) := by linarith only [hn.long]
  have big : 100000 ≤ (t:ℝ) := by
    apply le_trans _ (Nat.cast_le.mpr lo)
    apply le_trans _ (start_sq n)
    exact hL.trans (le_self_pow₀ (by linarith only [hL]) (by decide))
  have hl : 1.30499 * (t:ℝ) ≤ (⌊(1.305:ℝ) * t⌋₊ : ℝ) := by
    linarith only [big, Nat.lt_floor_add_one ((1.305:ℝ) * t)]
  have hpow := hn.power (x := 0.0241) (y := 1) (by norm_num)
  rw [rpow_one] at hpow
  have hsmall : 1.305 ≤ log (n:ℝ)^10 :=
    le_trans (by linarith only [hL]) (le_self_pow₀ (by linarith only [hL]) (by decide))
  refine ⟨Nat.cast_le (α := ℝ) |>.mp (by linarith only [big,hl]), ?_, hl⟩
  apply (Nat.cast_le (α := ℝ)).mp
  exact (Nat.floor_le (by positivity : 0 ≤ (1.305:ℝ)*t)).trans
    ((mul_le_mul hsmall up (by positivity) (by positivity)).trans hpow)


private theorem final_factor (hv : v ∈ CostTrain.available) :
    3 ≤ (lastScale v:ℝ)/100 ∧ (lastScale v:ℝ)/100 ≤ M₀ ∧
    (lastScale v:ℝ)/100 < (1.30499:ℝ)^((v.H:ℝ)/10) := by
  obtain ⟨lo,hi⟩ := (chain hv).2
  have eq : v.H = 81 := by omega
  rw [eq, lastScale, eq]
  have hx := power_stops.2
  norm_num [M₀] at hx ⊢
  exact hx

private theorem terminal_gain (hn : Room n) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0241:ℝ)) (lev : q.k ≤ q.U)
    (hv : v ∈ CostTrain.available) {t : ℕ} (low : start n ≤ t) (ht : q.k = (t:ℝ))
    (out : AtRow z ord q t (lastScale v) 1305) : Gain z ord q v := by
  let k := ⌊(1.305:ℝ) * t⌋₊
  obtain ⟨inc, cap, bound⟩ := level_floor hn low (ht ▸ (lev.trans small.le))
  have k_ge : q.k ≤ (k:ℝ) := ht.le.trans (Nat.cast_le.mpr inc)
  have ratio : 1.30499 ≤ (k:ℝ)/q.k := by rw [le_div_iff₀ q.hk, ht]; exact bound
  let s : ℝ := (lastScale v:ℝ)/100 * q.r
  obtain ⟨hlo, hhi, hpow⟩ := final_factor hv
  have hs : q.r ≤ s := le_mul_of_one_le_left q.hr.le (by linarith only [hlo])
  have he : q.U ≤ E z ord s := good.vol.le.trans (increasing q.hr.le hs)
  have hU : 1 ≤ (E z ord s / q.U) ^ ((v.G:ℝ)/100) :=
    Real.one_le_rpow ((one_le_div q.hU).mpr he) (by positivity)
  let q' : State := ⟨s, E z ord s, k, q.hr.trans_le hs, q.hU.trans_le he, q.hk.trans_le k_ge⟩
  have rad : q'.r/q.r = (lastScale v:ℝ)/100 := mul_div_cancel_right₀ _ q.hr.ne'
  obtain ⟨μ, acc⟩ := out
  rw [show ((1305:ℕ):ℝ)/1000 = 1.305 by norm_num] at acc
  have new : Good z ord q' :=
    ⟨good.size.trans hs, rfl, k, low.trans inc, cap, rfl, μ, acc⟩
  refine ⟨q', new, (show (2:ℝ) ≤ 3 by norm_num).trans (hlo.trans rad.ge), rad.le.trans hhi, k_ge, ?_⟩
  rw [rad]
  have hpos := q.hk
  apply hpow.le.trans
  apply (Real.rpow_le_rpow (by norm_num) ratio (by positivity)).trans
  exact le_mul_of_one_le_left (by positivity) hU


/-- Iterate the fourteen training rows, including the two auxiliary levels. An earlier state with the
required gain ends the iteration immediately. If every row supplies a law,
the final law itself gives the improved state. -/
theorem promote_of_rows (hn : Room n) {P : State → CostTrain.Column → Prop} (step : RowStep P z ord) :
    ∀ q : State, Good z ord q → q.U < (n:ℝ)^(0.0241:ℝ) → q.k ≤ q.U →
    M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) → ¬ Fixed z ord q.r →
    ∀ v, CostTrain.Selected n q v → P q v → (∀ b ∈ CostTrain.tests v, CostTrain.Valid v b) →
      Gain z ord q v := by
  intro q good small lev radius nofixed v sel access fees
  obtain ⟨t, low, _, ht, μ, acc⟩ := good.law
  have current : AtRow z ord q t 300 1000 := by
    refine ⟨μ, ?_⟩
    rw [show ((1000:ℕ):ℝ)/1000 = 1 by norm_num, one_mul, Nat.floor_natCast]
    exact acc.enlarge q.hr.le (le_mul_of_one_le_left q.hr.le (by norm_num))
  have go (b : Row) (hb : b ∈ CostTrain.tests v)
      (cur : AtRow z ord q t b.s b.b) : Gain z ord q v ∨ AtRow z ord q t b.out b.c := by
    obtain ⟨ν, hν⟩ := cur
    exact step q good small lev radius nofixed v sel access b hb (fees b hb) t ht ν hν
  rcases iterate go (CostTrain.tests v) (fun _ h => h) (chain sel.1).1 current with done | out
  · exact done
  · exact terminal_gain hn good small lev sel.1 low ht out

/-- Include both the volume bound on a good level and the independently
verified fee inequalities, requiring just the chosen column. -/
theorem promote (hn : Room n) {P : State → CostTrain.Column → Prop} (step : RowStep P z ord) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0241:ℝ)) (radius : M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ))
    (nofixed : ¬ Fixed z ord q.r) (sel : CostTrain.Selected n q v) (access : P q v) : Gain z ord q v :=
  promote_of_rows hn step q good small (levels hn q good) radius nofixed v sel access
    (CostTrain.availableFees v sel.1)

end Six.Training

#print axioms Six.Training.promote_of_rows
#print axioms Six.Training.promote
end
end

section
/- Six/AmplifyLength.lean -/
/-!
Symmetry and ordinary length in the amplification of paper.tex, lines
1517–1537. The two expressions for the amplified law are equal even when
the two laws are not symmetric.
-/

noncomputable section

namespace Six.AmplifyLength

open GroupDiameter Babai.Alt BlockNext

variable {n : ℕ}

theorem eq (μ C : Law (A n)) (h : ℕ) :
    (μ ^ 2 * C ^ 2) ^ h * μ ^ 2 = μ * ((μ * C) * (C * μ)) ^ h * μ := by
  induction h with
  | zero => simp [pow_two]
  | succ h ih =>
    rw [pow_succ' (μ ^ 2 * C ^ 2), mul_assoc, ih, pow_succ' ((μ * C) * (C * μ))]
    simp only [pow_two, mul_assoc]

private def rev (μ : Law (A n)) := μ.map (·⁻¹)

private theorem rev_mul (μ ν : Law (A n)) : rev (μ * ν) = rev ν * rev μ := by
  apply Law.ext'
  intro f
  simp only [rev, Law.ex_map, ex_mul, mul_inv_rev]
  exact Law.ex_comm μ ν _

private theorem rev_pow (μ : Law (A n)) (h : ℕ) : rev (μ ^ h) = (rev μ) ^ h := by
  induction h with
  | zero =>
    rw [pow_zero, pow_zero]
    apply Law.ext'
    intro f
    change ((Law.pure (1 : A n)).map (·⁻¹)).ex f = (Law.pure 1).ex f
    rw [Law.ex_map, Law.ex_pure, inv_one, Law.ex_pure]
  | succ h ih => rw [pow_succ, rev_mul, ih, pow_succ']

private theorem rev_mass (μ : Law (A n)) (b : A n) : (rev μ).mass b = μ.mass b⁻¹ := by
  have e := Law.mass_map_of_injective μ (f := fun g => g⁻¹) inv_injective b⁻¹
  rw [inv_inv] at e
  exact e

theorem symmetric (μ C : Law (A n)) (h : ℕ)
    (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g) (hC : ∀ g, C.mass g⁻¹ = C.mass g) :
    ∀ b, ((μ ^ 2 * C ^ 2) ^ h * μ ^ 2).mass b⁻¹ =
      ((μ ^ 2 * C ^ 2) ^ h * μ ^ 2).mass b := by
  have eμ : rev μ = μ := Law.ext_mass fun g => (rev_mass μ g).trans (hμ g)
  have eC : rev C = C := Law.ext_mass fun g => (rev_mass C g).trans (hC g)
  intro b
  rw [eq, ← rev_mass]
  simp only [rev_mul, rev_pow, eμ, eC, mul_assoc]

theorem bound (ord : WalkState.Ordinary (A n)) (μ C : Law (A n)) (h : ℕ) {r : ℝ}
    (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g) (hC : ∀ g, C.mass g⁻¹ = C.mass g)
    (sμ : ∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R * r^2)
    (sC : ∀ b, C.mass b ≠ 0 → ord.L b ≤ ord.R * r^2) :
    let M := (μ ^ 2 * C ^ 2) ^ h * μ ^ 2
    (∀ b, M.mass b⁻¹ = M.mass b) ∧
    (∀ b, M.mass b ≠ 0 → ord.L b ≤ 2 * (2*(h:ℝ) + 1) * ord.R * r^2) := by
  refine ⟨symmetric μ C h hμ hC, ?_⟩
  let a := ord.R * r^2
  have sq (p : Law (A n)) (hp : LengthBound ord.L p.mass a) :
      LengthBound ord.L (p ^ 2).mass (2 * a) := by
    rw [BlockSpectrum.mass_power]
    simpa using hp.power ord.unit ord.sub 2
  have pair : LengthBound ord.L (μ ^ 2 * C ^ 2).mass (2*a + 2*a) := by
    rw [BlockSpectrum.mass_mix]
    exact (sq μ sμ).mix (sq C sC) ord.sub
  have many : LengthBound ord.L ((μ ^ 2 * C ^ 2) ^ h).mass ((h:ℝ) * (2*a + 2*a)) := by
    rw [BlockSpectrum.mass_power]
    exact pair.power ord.unit ord.sub h
  change LengthBound ord.L ((μ ^ 2 * C ^ 2) ^ h * μ ^ 2).mass _
  rw [BlockSpectrum.mass_mix]
  exact (many.mix (sq μ sμ) ord.sub).mono (le_of_eq (by unfold a; ring))

theorem weighted (ord : WalkState.Ordinary (A n)) (μ C : Law (A n)) (h : ℕ)
    {r a : ℝ}
    (sμ : ∀ b, μ.mass b ≠ 0 → ord.L b ≤ ord.R * (a*r)^2)
    (sC : ∀ b, C.mass b ≠ 0 → ord.L b ≤ ord.R * r^2) :
    ∀ b, (((μ ^ 2 * C ^ 2) ^ h) * μ ^ 2).mass b ≠ 0 →
      ord.L b ≤ 2 * (((h:ℝ) + 1)*a^2 + h) * ord.R * r^2 := by
  let u := ord.R * (a*r)^2
  let v := ord.R * r^2
  have sq (p : Law (A n)) (c : ℝ) (hp : LengthBound ord.L p.mass c) :
      LengthBound ord.L (p ^ 2).mass (2 * c) := by
    rw [BlockSpectrum.mass_power]
    simpa using hp.power ord.unit ord.sub 2
  have pair : LengthBound ord.L (μ ^ 2 * C ^ 2).mass (2*u + 2*v) := by
    rw [BlockSpectrum.mass_mix]
    exact (sq μ u sμ).mix (sq C v sC) ord.sub
  have many : LengthBound ord.L ((μ ^ 2 * C ^ 2) ^ h).mass ((h:ℝ) * (2*u + 2*v)) := by
    rw [BlockSpectrum.mass_power]
    exact pair.power ord.unit ord.sub h
  change LengthBound ord.L ((μ ^ 2 * C ^ 2) ^ h * μ ^ 2).mass _
  rw [BlockSpectrum.mass_mix]
  exact (many.mix (sq μ u sμ) ord.sub).mono (le_of_eq (by unfold u v; ring))

end Six.AmplifyLength
end
end

section
/- Six/AmplifyEnergy.lean -/
/-! The symmetric amplification of paper.tex lines 1517–1533. The two
squared factors need not commute. Their estimates for the same vector
compose in the order of the word. -/

noncomputable section
namespace Six.AmplifyEnergy
open GroupDiameter Babai.Alt OnAlt WalkCondition WalkPotential WithLp TraceFinal

variable {n j h : ℕ} {z : OnAlt.Vector n j} {μ C : Law (A n)} {r : ℝ}

private theorem copies_mul (g b : A n) (x : Space (A n) j) :
    copies (A n) j (g*b) x = copies (A n) j g (copies (A n) j b x) := by
  rw [map_mul]
  rfl

private theorem mean_mul (p q : Law (A n)) :
    meanOp (copies (A n) j) (p*q).mass =
      (meanOp (copies (A n) j) p.mass).comp (meanOp (copies (A n) j) q.mass) := by
  rw [BlockSpectrum.mass_mix]
  apply LinearMap.ext
  intro x
  exact mean_mix (copies (A n) j) copies_mul _ _ x

/-- Each symmetric square is charged to the energy of a single step. -/
theorem square (z : OnAlt.Vector n j) (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g) :
    StepBound (meanOp (copies (A n) j) (μ^2).mass) (toLp 2 z) (2.415 * Energy z μ) := by
  let ρ := copies (A n) j
  have hrep : ∀ g b x, ρ (g*b) x = ρ g (ρ b x) := copies_mul
  have hsym := mean_symmetric ρ hrep hμ
  have hl : IsLaw μ.mass := ⟨μ.mass_nonneg, μ.sum_mass⟩
  have hsq : meanOp ρ (μ^2).mass = meanOp ρ (gram μ.mass) := by
    rw [pow_two, mean_mul]
    apply LinearMap.ext
    intro x
    exact (symmetric_square ρ hrep hsym x).symm
  rw [hsq, Energy, TraceFinal.energy_eq]
  exact symmetric_step ρ hrep hl hsym (toLp 2 z)

/-- Keep distinct prices for the two laws. The initial square appears
one more time than the middle square. -/
theorem weighted (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g) (hC : ∀ g, C.mass g⁻¹ = C.mass g) :
    Energy z (((μ^2 * C^2)^h)*μ^2) ≤
      2.415 * (((h:ℝ)+1) * Energy z μ + (h:ℝ) * Energy z C) := by
  let ρ := copies (A n) j
  have hrep : ∀ g b x, ρ (g*b) x = ρ g (ρ b x) := copies_mul
  let p := ((μ^2 * C^2)^h)*μ^2
  have hl : IsLaw p.mass := ⟨p.mass_nonneg, p.sum_mass⟩
  have hu := square z hμ
  have hv := square z hC
  have hh := (((hu.comp hv).pow h).comp hu).displacement
  rw [Energy, TraceFinal.energy_eq]
  unfold D
  rw [mean_displacement ρ hl]
  unfold p
  rw [mean_mul, BlockSpectrum.mass_power, mean_power ρ hrep, mean_mul]
  refine hh.trans_eq ?_
  ring

theorem bound (hμ : ∀ g, μ.mass g⁻¹ = μ.mass g) (hC : ∀ g, C.mass g⁻¹ = C.mass g)
    (eμ : Energy z μ ≤ r^2) (eC : Energy z C ≤ r^2) :
    Energy z (((μ^2 * C^2)^h)*μ^2) ≤ 2.415 * (2*(h:ℝ)+1) * r^2 := by
  refine (weighted hμ hC).trans ?_
  calc
    _ ≤ 2.415 * (((h:ℝ)+1) * r^2 + (h:ℝ) * r^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left eμ (by positivity))
        (mul_le_mul_of_nonneg_left eC (by positivity))) (by norm_num)
    _ = _ := by ring

end Six.AmplifyEnergy
end
end

section
/- Six/AmplifyBase.lean -/
/-! The common product walk at one training state. Lines 1504–1539 and
3102–3107. The driving law and the ball may have different radii. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt RouteExitKernel.RandomPrefix
variable {n j k t : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {r γ : ℝ} {μ : Law (A n)} {B : Finset (A n)}

def prodMean (μ : Law (A n)) (hb : B.Nonempty) : Babai.Law (univ : Finset (A n)) :=
  (asMean μ).product (Babai.Law.uniform hb) (fun _ _ _ _ => mem_univ _)

theorem prod_eq (μ : Law (A n)) (hb : B.Nonempty) {X : Type} [MulAction (A n) X]
    (f : X → ℝ) :
    (asMean (μ * unifOn B hb)).act f = (prodMean μ hb).act f := by
  funext x
  change (μ * unifOn B hb).ex (fun g => f (g • x)) =
    μ.ex (fun g => ((B.card:ℝ)⁻¹ * ∑ h ∈ B, f ((g*h) • x)))
  simp_rw [GroupDiameter.ex_mul,ex_unifOn,inv_mul_eq_div]

def Layers (μ : Law (A n)) (hb : B.Nonempty) (u k t : ℕ) (γ : ℝ) : Prop :=
  ∀ i, k < i → i ≤ t → OnLayer (prodMean μ hb) i ((n:ℝ)^(-γ*(u:ℝ)))

theorem layers {u : ℕ} (hn : Room n) (hb : B.Nonempty) (lowLevel : u ≤ k) (_hk : k ≤ t) (ht : t+2 ≤ n)
    (hg : γ ≤ 0.020) (sym : ∀ g, μ.mass g⁻¹ = μ.mass g)
    (mix : Relative.Graded (asMean (μ^2)) k)
    (next : Layers μ hb u k t γ) :
    ∀ l ≤ t, (asMean (μ * unifOn B hb)).Damps (Tuples n l) ((n:ℝ)^(-γ*(u:ℝ))) := by
  have low : (n:ℝ)^(-0.105*(k:ℝ)) ≤ (n:ℝ)^(-γ*(u:ℝ)) := by
    apply rpow_le_rpow_of_exponent_le hn.one.le
    linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) u),Nat.cast_le (α:=ℝ) |>.mpr lowLevel,
      Nat.cast_nonneg (α := ℝ) k]
  intro l hl
  rcases le_total k l with hi | lo
  · have start : (prodMean μ hb).Damps (Tuples n k) ((n:ℝ)^(-γ*(u:ℝ))) :=
      ((Column.damp sym (by unfold MomentCheapRow.eps; positivity) mix.top).mono low).right
        (Babai.Law.uniform hb) (fun _ _ _ _ => mem_univ _)
    intro f hf
    rw [prod_eq]
    exact all_layers hi (by omega) start (fun m hm le => next m hm (le.trans hl)) f hf
  have weak : Relative.grade n k l ≤ (n:ℝ)^(-0.105*(k:ℝ)) := by
    apply rpow_le_rpow_of_exponent_le hn.one.le
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr lo]
  intro f hf
  rw [prod_eq]
  exact (((Column.damp sym (by unfold Relative.grade; positivity) (mix l lo)).mono
    (weak.trans low)).right (Babai.Law.uniform hb) (fun _ _ _ _ => mem_univ _)) f hf

theorem ball_info (hb : (WalkStabiliser.ball (WalkState.metric z ord) r).Nonempty) :
    let C := unifOn _ hb
    (∀ g, C.mass g⁻¹ = C.mass g) ∧
    (∀ g, C.mass g ≠ 0 → ord.L g ≤ ord.R * r^2) ∧ Energy z C ≤ r^2 := by
  let B := WalkStabiliser.ball (WalkState.metric z ord) r
  have both (g : A n) (hg : g ∈ B) :
      max (TraceFinal.D z g) (√(ord.L g / ord.R)) ≤ r :=
    (WalkStabiliser.mem_ball (WalkState.metric z ord)).mp hg
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro g
    have eq : g⁻¹ ∈ B ↔ g ∈ B := by
      unfold B
      rw [WalkStabiliser.mem_ball, WalkStabiliser.mem_ball, WalkStabiliser.len,
        WalkStabiliser.len,TraceQuotients.ell_inv _ _ _ (WalkState.metric z ord).inv]
    unfold B at eq
    simp only [mass_unifOn,eq]
  · intro g hg
    have hmem : g ∈ B := by
      by_contra bad
      exact hg (by rw [mass_unifOn,ite_eq_right bad])
    rw [mul_comm, ← div_le_iff₀ ord.pos]
    exact (sqrt_le_iff.mp (max_le_iff.mp (both g hmem)).2).2
  rw [RouteExitEnergy.energy_expectation]
  apply Law.ex_le_const_support
  rw [support_unifOn]
  exact fun g hg => pow_le_pow_left₀ (norm_nonneg _) (max_le_iff.mp (both g hg)).1 2

end Six.Training
end
end

section
/- Six/Amplify.lean -/
/-! Amplify the row's harmonic estimates to the required accurate law.
The number of copies, target floor and length agree with the fee table. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt RouteExitKernel.RandomPrefix CostTrainRow
variable {n j k t : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}
  {r b c s p out : ℝ} {N : ℕ} {μ : Law (A n)}

theorem pairs_count (out : ℝ) : ∃ h : ℕ, m out = 2*h := by
  unfold m
  split_ifs
  · exact ⟨48, rfl⟩
  · exact ⟨⌊0.999^2 * out^2 / 4.84⌋₊ - 1,by omega⟩

/-- The driving law can be the previously constructed auxiliary law. The
uniform ball in each pair still has its original radius. -/
def drive (c : ℝ) (μ ν : Law (A n)) := if priorLevel c = 1 then μ else ν

theorem driving {ν : Law (A n)} (row : Valid b c s p out N)
    (orig : Accurate z ord r k μ)
    (prev : Accurate z ord (s*r) ⌊b*k⌋₊ ν) :
    Accurate z ord (inputRadius c s*r) (input c k) (drive c μ ν) := by
  unfold input inputRadius drive
  split_ifs with h
  · rwa [h,one_mul,one_mul,Nat.floor_natCast]
  · rw [row.prev_eq.resolve_left h]
    exact prev

theorem restore {h : ℕ} (hn : Room n) (hk : 200000 ≤ k)
    (ht : (t:ℝ) ≤ c*k) (hm : m out = 2*h) (mp : 0 < m out) :
    ∀ l ≤ t, 2 * (n:ℝ)^((l:ℝ)-input c k-gamma c out*k*(2*h:ℕ)) ≤ Relative.grade n t l := by
  intro l _
  unfold Relative.grade
  have ha : gamma c out * (m out:ℝ) = 1.105*c - priorLevel c + 0.0005 :=
    div_mul_cancel₀ _ (Nat.cast_pos.mpr mp).ne'
  rw [hm,Nat.cast_mul,Nat.cast_ofNat] at ha
  have two : (2:ℝ) ≤ log (n:ℝ)^10 :=
    (show 2 ≤ log n by linarith only [hn.long]).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  refine (mul_le_mul_of_nonneg_right two (by positivity)).trans (hn.power ?_)
  have floor : priorLevel c * k < (input c k:ℝ)+1 := Nat.lt_floor_add_one _
  have lower : 200000 ≤ (k:ℝ) := by exact_mod_cast hk
  push_cast
  linarith only [congrArg (fun x : ℝ => x * (k:ℝ)) ha,ht,floor,lower]

theorem amplify (hn : Room n) (hk : 200000 ≤ k) (ht : input c k ≤ t) (space : t + 2 ≤ n)
    (level : (t:ℝ) ≤ c*k) (row : Valid b c s p out N)
    (hμ : Accurate z ord (inputRadius c s*r) (input c k) μ)
    (hb : (WalkStabiliser.ball (WalkState.metric z ord) r).Nonempty)
    (next : Layers μ hb k (input c k) t (gamma c out)) :
    ∃ ν, Accurate z ord (out*r) t ν := by
  let C := unifOn _ hb
  obtain ⟨h,hm⟩ := pairs_count out
  obtain ⟨symC,shortC,ec⟩ := ball_info hb
  obtain ⟨symP,shortP,ep,mix⟩ := hμ
  have sym := AmplifyLength.symmetric μ C h symP symC
  have short := AmplifyLength.weighted ord μ C h shortP shortC
  have e : OnAlt.Energy z μ ≤ (inputRadius c s*r)^2 := by
    nlinarith only [ep,sq_nonneg (inputRadius c s*r)]
  have cost : OnAlt.Energy z (((μ^2 * C^2)^h)*μ^2) ≤
      2.415 * (((h:ℝ)+1)*(inputRadius c s)^2+h) * r^2 := by
    apply (AmplifyEnergy.weighted (h:=h) symP symC).trans
    rw [mul_pow] at e
    linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (h:ℝ)+1),
      mul_le_mul_of_nonneg_left ec (Nat.cast_nonneg (α:=ℝ) h)]
  have dp := layers hn hb (row.input_bounds k).1 ht space row.gamma_high.le symP mix next
  refine ⟨(μ^2 * C^2)^h * μ^2,sym,?_,?_,?_⟩
  · intro g hg
    apply (short g hg).trans
    have ho := row.ordinary
    rw [hm,Nat.cast_mul,Nat.cast_ofNat] at ho
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right ho.le (mul_nonneg ord.pos.le (sq_nonneg r))]
  · apply cost.trans
    have ho := row.rms
    rw [hm,Nat.cast_mul,Nat.cast_ofNat] at ho
    rw [mul_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right ho.le (sq_nonneg r)]
  · rw [AmplifyLength.eq]
    rw [AmplifyLength.eq] at sym
    exact Column.amplify hn space symP symC mix dp h sym
      (restore hn hk level hm row.m_pos)

end Six.Training
#print axioms Six.Training.amplify
end
end

section
/- Six/TrainingLayers.lean -/
/-! Derive all the promotion steps from the individual harmonic estimates.
The input law for the older level and the mask law may be different. -/
noncomputable section
open Real Finset GroupDiameter Babai.Alt Diameter250 Vtlean.NonVN
namespace Six.Training
open OnAlt CostSaving
open CostTrainRow (gamma)
variable {n j : ℕ} {z : OnAlt.Vector n j} {ord : WalkState.Ordinary (A n)}

def Estimates (P : State → CostTrain.Column → Prop) (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) : Prop :=
  ∀ q : State, Good z ord q → q.U < (n:ℝ)^(0.0241:ℝ) → q.k ≤ q.U →
    M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) → ¬ Fixed z ord q.r →
    ∀ v, CostTrain.Selected n q v → P q v → ¬ Gain z ord q v →
    ∀ b ∈ CostTrain.tests v, CostTrain.Valid v b →
    ∀ t : ℕ, q.k = (t:ℝ) → start n ≤ t →
    ∀ mask, Accurate z ord (((b.s:ℝ)/100)*q.r) ⌊((b.b:ℝ)/1000)*t⌋₊ mask →
    ∀ μ, Accurate z ord q.r t μ →
    ∀ hb : (WalkStabiliser.ball (WalkState.metric z ord) q.r).Nonempty,
      Layers (drive (b.c/1000) μ mask) hb t (CostTrainRow.input (b.c/1000) t) ⌊((b.c:ℝ)/1000)*t⌋₊ (gamma (b.c/1000) (b.out/100))

theorem rows (hn : Room n) {P : State → CostTrain.Column → Prop} (layers : Estimates P z ord) : RowStep P z ord := by
  intro q good small ku rad free v selected access b hb paid t ht mask acc
  by_cases gain : Gain z ord q v
  · exact Or.inl gain
  right
  obtain ⟨u,lo,_,hu,μ,orig⟩ := good.law
  have ut : u = t := Nat.cast_injective (R := ℝ) (hu.symm.trans ht)
  subst u
  have tpos : 0 < (t:ℝ) := ht ▸ q.hk
  have big : 200000 ≤ t := MomentPayment.big hn lo
  have fit := (paid.row.input_bounds t).2.2.1
  have two : (b.c:ℝ)/1000 ≤ 2 :=
    by linarith only [paid.row.p_high,paid.row.c_sub_p]
  have ball := show (WalkStabiliser.ball (WalkState.metric z ord) q.r).Nonempty from
    ⟨1,WalkStabiliser.ball_one _ q.hr.le⟩
  have lev := Nat.floor_le (show 0 ≤ (b.c:ℝ)/1000*t by positivity)
  refine amplify hn big fit ?_ lev paid.row (driving paid.row orig acc) ball
    (layers q good small ku rad free v selected access gain b hb paid t ht lo
      mask acc μ orig ball)
  have hpow := hn.power (x := 0.0241) (y := 1) (by norm_num)
  rw [rpow_one] at hpow
  have lim : 4 ≤ log (n:ℝ)^10 :=
    le_trans (by linarith only [hn.long]) (le_self_pow₀ (by linarith only [hn.long]) (by decide))
  have kt : (t:ℝ) ≤ (n:ℝ)^(0.0241:ℝ) := ht ▸ ku.trans small.le
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [lev,mul_le_mul_of_nonneg_right two tpos.le,
    Nat.one_le_cast (α := ℝ) |>.mpr (show 1 ≤ t by omega),
    (mul_le_mul lim kt tpos.le (by positivity)).trans hpow]

end Six.Training
#print axioms Six.Training.rows
end
end

section
/- Six/WalkAverage.lean -/
/-! The mean square cost of a product of two differences. For the
coset record one may fix the conjugator and the second mask first, then
use independent pairs (mask, commuter) and independent power indices.
See paper.tex 2206–2229. -/
noncomputable section
namespace Six.WalkAverage
open Finset Real RouteCoset
open scoped InnerProductSpace

structure Draw (α : Type*) where
  I : Finset α
  μ : α → ℝ
  nn : ∀ i ∈ I, 0 ≤ μ i
  mass : ∑ i ∈ I, μ i = 1

namespace Draw
variable {α β : Type*} (p : Draw α) (q : Draw β)

def avg (f : α → ℝ) := ∑ i ∈ p.I, p.μ i * f i

theorem const (c : ℝ) : p.avg (fun _ => c) = c := by
  rw [avg,← sum_mul,p.mass,one_mul]

theorem le_const {f : α → ℝ} {c : ℝ} (h : ∀ i ∈ p.I, f i ≤ c) : p.avg f ≤ c :=
  (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (p.nn i hi))).trans_eq
    (p.const c)

theorem swap (f : α → β → ℝ) :
    p.avg (fun i => q.avg (f i)) = q.avg (fun j => p.avg (fun i => f i j)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

def prod : Draw (α × β) where
  I := p.I ×ˢ q.I
  μ i := p.μ i.1 * q.μ i.2
  nn _ h := mul_nonneg (p.nn _ (mem_product.mp h).1) (q.nn _ (mem_product.mp h).2)
  mass := by simp only [sum_product,← mul_sum,q.mass,mul_one,p.mass]

theorem pair (f : α × β → ℝ) :
    (p.prod q).avg f = p.avg (fun i => q.avg (fun j => f (i,j))) := by
  simp only [avg,prod,sum_product,mul_sum,mul_assoc]

def unif (S : Finset α) (hs : S.Nonempty) : Draw α where
  I := S
  μ _ := (S.card:ℝ)⁻¹
  nn _ _ := by positivity
  mass := by
    have := card_pos.mpr hs
    simp only [sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

theorem uniform_eq {S : Finset α} (hs : S.Nonempty) (f : α → ℝ) :
    (unif S hs).avg f = (S.card:ℝ)⁻¹ * ∑ i ∈ S, f i := by
  simp only [avg,unif,mul_sum]


variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (ρ : G →* V →ₗᵢ[ℝ] V) (F : α → G)

def mean (v : V) := ∑ i ∈ p.I, p.μ i • ρ (F i) v

def gram : V →ₗ[ℝ] V := ∑ i ∈ p.I, p.μ i •
  ∑ j ∈ p.I, p.μ j • (ρ ((F i)⁻¹ * F j)).toLinearMap

theorem formula (x y : V) :
    ⟪p.gram ρ F x,y⟫_ℝ =
    p.avg (fun i => p.avg (fun j => ⟪ρ ((F i)⁻¹ * F j) x,y⟫_ℝ)) := by
  simp [gram,LinearMap.sum_apply,sum_inner,real_inner_smul_left,avg]

theorem inner_eq (x y : V) :
    ⟪p.gram ρ F x,y⟫_ℝ = ⟪p.mean ρ F x,p.mean ρ F y⟫_ℝ := by
  rw [formula,mean,mean,inner_sum]
  simp only [avg,real_inner_smul_right,sum_inner,real_inner_smul_left,← mul_sum]
  refine sum_congr rfl fun i _ => congrArg (p.μ i * ·) (sum_congr rfl fun j _ => ?_)
  rw [← (ρ (F i)).inner_map_map (ρ ((F i)⁻¹ * F j) x) y]
  have eq : ρ (F i) (ρ ((F i)⁻¹ * F j) x) = ρ (F j) x := by
    change (ρ (F i) * ρ ((F i)⁻¹ * F j)) x = _
    rw [← map_mul,mul_inv_cancel_left]
  rw [eq]

theorem pos : PositiveContraction (p.gram ρ F) := by
  apply gram_positive (p.mean ρ F) _ (p.inner_eq ρ F)
  intro x
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
  refine le_of_eq ((sum_congr rfl ?_).trans (p.const ‖x‖))
  intro i hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (p.nn i hi),LinearIsometry.norm_map]

theorem move (z : V) {s : ℝ}
    (hs : ∀ i ∈ p.I, ‖ρ (F i) z - z‖ ≤ s) :
    ‖z‖^2 - ⟪p.gram ρ F z,z⟫_ℝ ≤ s^2 := by
  have h := p.le_const (f := fun i => ‖ρ (F i) z - z‖^2)
    (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hs i hi) 2)
  have e : p.avg (fun i => ‖ρ (F i) z - z‖^2) = 2 * (‖z‖^2 - ⟪p.mean ρ F z,z⟫_ℝ) := by
    simp only [mean,avg,sum_inner,real_inner_smul_left,norm_sub_sq_real,
      LinearIsometry.norm_map,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,p.mass]
    simp only [mul_left_comm (p.μ _) (2:ℝ),← mul_sum]
    ring
  have h0 := sq_nonneg ‖p.mean ρ F z - z‖
  rw [norm_sub_sq_real] at h0
  rw [inner_eq,real_inner_self_eq_norm_sq]
  linarith only [h,e,h0]

theorem sub_twice (f : α → ℝ) (c : ℝ) :
    p.avg (fun i => 2 * (c - f i)) = 2 * (c - p.avg f) := by
  simp only [avg,mul_left_comm (p.μ _) (2:ℝ),mul_sub,← mul_sum,sum_sub_distrib,← sum_mul,p.mass]
  ring

theorem energy (H : β → G) (z : V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hp : ∀ i ∈ p.I, ‖ρ (F i) z - z‖ ≤ s + t/1000000)
    (hq : ∀ i ∈ q.I, ‖ρ (H i) z - z‖ ≤ t + t/1000000) :
    p.avg (fun i => p.avg (fun j => q.avg (fun a => q.avg (fun b =>
      ‖ρ ((F i)⁻¹ * F j * ((H a)⁻¹ * H b)) z - z‖^2)))) ≤ radiusSq s t (1/20000) := by
  have eq (g h : G) :
      ‖ρ (g * h) z - z‖^2 = 2 * (‖z‖^2 - ⟪ρ h z,ρ g⁻¹ z⟫_ℝ) := by
    have e : ρ g (ρ g⁻¹ z) = z := by
      change (ρ g * ρ g⁻¹) z = _
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [norm_sub_sq_real,LinearIsometry.norm_map,← (ρ g).inner_map_map (ρ h z) (ρ g⁻¹ z),e,
      map_mul]
    change ‖z‖^2 - 2 * ⟪ρ g (ρ h z),z⟫_ℝ + ‖z‖^2 = _
    ring


  have e' (g : G) (x : V) : ⟪x,ρ g⁻¹ z⟫_ℝ = ⟪ρ g x,z⟫_ℝ := by
    have e : ρ g (ρ g⁻¹ z) = z := by
      change (ρ g * ρ g⁻¹) z = _
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [← (ρ g).inner_map_map x (ρ g⁻¹ z),e]
  apply le_trans _ (energy_slack (p.pos ρ F) (q.pos ρ H) hs hst
    (p.move ρ F z hp) (q.move ρ H z hq))
  simp only [eq,sub_twice]
  simp_rw [← q.formula ρ H,e',← p.formula ρ F]
  exact le_of_eq (by rw [real_inner_comm])

end Draw
end Six.WalkAverage
end
end

section
/- Six/WalkLift.lean -/
/-! Lifting and uniqueness at displacement scale, paper.tex lines
176–184, 2193–2207 and 3244–3246. The fixed-letter test is used only on
differences, and all exponents up to 10000 n are allowed. -/
noncomputable section
namespace Six.WalkLift
open Finset Equiv Real Babai Babai.Alt Diameter250
open Six.WalkState Six.CycleList Six.CycleInterval Six.RouteCoset

variable {n k : ℕ} {z : OnAlt.Vector n k} {ρ s : ℝ} {u : A n}
  {ord : Ordinary (A n)}

def Test (z : OnAlt.Vector n k) (s ρ : ℝ) : Prop :=
  ∀ g : A n, g ≠ 1 → TraceFinal.D z g ≤ s * (n:ℝ)^(0.002:ℝ) →
    ((fixed g).card:ℝ) < (n:ℝ)^ρ

theorem cap (hn : Room n) : 10000 * n ≤ 2 ^ steps n := by
  have l2 := Real.log_two_gt_d9
  have l10 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 10000 by norm_num)
  have h : (10000:ℝ)*n ≤ 2^steps n := by
    rw [← log_le_log_iff (by have := hn.pos; positivity) (by positivity),
      log_mul (by norm_num) hn.pos.ne',log_pow]
    have a : 6 * log n ≤ steps n := Nat.le_ceil _
    linarith only [hn.long, l10, a,
      mul_le_mul_of_nonneg_left l2.le (Nat.cast_nonneg (α:=ℝ) (steps n))]
  exact_mod_cast h

theorem large (hn : Room n) (hs : 0 < s) : 1000 * s ≤ s * (n:ℝ)^(0.002:ℝ) := by
  rw [mul_comm, rpow_def_of_pos hn.pos]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  linarith only [hn.long, add_one_le_exp (log n * 0.002)]

theorem Test.agreements (test : Test z s ρ) (hn : Room n) (hs : 0 < s)
    {a b : A n} (ha : TraceFinal.D z a ≤ 500*s)
    (hb : TraceFinal.D z b ≤ 500*s) (hne : a ≠ b) :
    (fixed (a⁻¹ * b)).card ≤ CycleStart.cutoff n ρ := by
  refine Nat.le_floor (test _ (fun h => hne (inv_mul_eq_one.mp h)) ?_).le
  refine (TraceFinal.D_mul z _ _).trans ?_
  rw [TraceFinal.D_inv]
  exact le_trans (by linarith only [ha,hb]) (large hn hs)


theorem Test.separated (test : Test z s ρ) (hn : Room n) (hs : 0 < s)
    {Y : Finset (A n)} (hY : ∀ g ∈ Y, TraceFinal.D z g ≤ 100*s)
    (hp : ∀ i : ℕ, 0 < i → i ≤ 10000*n → TraceFinal.D z (u^i) ≤ s)
    {d : ℕ} (hd : d ≤ 10000*n) :
    CycleLift.ConjSeparated (view Y) u.val d (CycleStart.cutoff n ρ) := by
  intro i hi hid v hv w hw hne
  rw [← Subgroup.coe_pow, view_conj] at hv hw
  have sub (a : A n) (ha : a ∈ conjugates Y (u ^ i)) : TraceFinal.D z a ≤ 500*s := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    have h := (TraceFinal.D_mul z (g * u^i) g⁻¹).trans
      (add_le_add_left (TraceFinal.D_mul z g (u^i)) _)
    rw [TraceFinal.D_inv] at h
    linarith only [h,hs,hY g hg,hp i hi (hid.trans hd)]
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  refine (card_le_card ?_).trans
    (test.agreements hn hs (sub b hb) (sub a ha) (fun h => hne (congrArg Subtype.val h.symm)))
  intro x hx
  exact mem_fixed.mpr (b.val.symm_apply_eq.mpr (mem_filter.mp hx).2)

def multiplicity (n : ℕ) := (n^2)^steps n


/-- The conjugating set can be an arbitrary subset of the displacement
ball. Restrict it to a fibre *before* applying the incidence estimate. -/
theorem Test.lifts (test : Test z s ρ) (hn : Room n) (hs : 0 < s) (hr : ρ ≤ 0.808)
    {Y : Finset (A n)} (hY : ∀ g ∈ Y, TraceFinal.D z g ≤ 100*s)
    (hp : ∀ i : ℕ, 0 < i → i ≤ 10000*n → TraceFinal.D z (u^i) ≤ s)
    {d b : ℕ} (hd : 0 < d) (hdn : d ≤ 10000*n)
    (hm : ∀ p : ℕ, p.Prime → threshold n ≤ (CycleRoots.mark (u.val^b) p).card) :
    Lifts (u^b) (u^d) Y (multiplicity n) := by
  intro v
  let Z := (fibre (u^d) Y v).image fun g => g⁻¹
  have hz (g : A n) (hg : g ∈ Z) : TraceFinal.D z g ≤ 100*s := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hg
    rw [TraceFinal.D_inv]
    exact hY _ (mem_filter.mp ha).1
  have hpos : 1 ≤ n := by have := hn.size; omega
  have hgap := CycleRootThreshold.gap hpos (show ρ ≤ 808/1000 by linarith only [hr])
  have h := CycleLift.conjugates_le (A := view Z) (u := u.val) (b := b)
    (M := threshold n) (D := CycleStart.cutoff n ρ) (by rw [Fintype.card_fin]; exact hpos)
    (by rw [Fintype.card_fin]; exact hgap)
    hd (hdn.trans (cap hn)) hm (test.separated hn hs hz hp hdn)
  rw [← Subgroup.coe_pow, ← Subgroup.coe_pow, view_conj, view_conj,
    card_view, card_view, Fintype.card_fin] at h
  have e (a : A n) : conjugates Z a = (fibre (u^d) Y v).image (conjugate a) := by
    simp [CycleList.conjugates,Z,image_image,Function.comp_def]
    rfl
  rw [e,e] at h
  have hle : ((fibre (u^d) Y v).image (conjugate (u^d))).card ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have hxv : conjugate (u^d) x = v := (mem_filter.mp hx).2
    have hyv : conjugate (u^d) y = v := (mem_filter.mp hy).2
    exact hxv.trans hyv.symm
  exact h.trans ((Nat.mul_le_mul_left _ hle).trans_eq (mul_one _))

theorem peak_size (hn : Room n) {a : ℕ} (hf : n ≤ (fixed (u^a)).card ^ 2) :
    (n:ℝ)^(499999/1000000:ℝ) ≤ ((fixed (u^a)).card : ℝ) := by
  refine (Real.rpow_le_rpow_of_exponent_le hn.one.le
    (show (499999/1000000:ℝ) ≤ 1/2 by norm_num)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by exact_mod_cast hf⟩

theorem fixed_tuples {a : ℕ} (t : ℕ) (z : Fin t ↪ Fin n)
    (hz : ∀ i, z i ∈ fixed (u^a)) : (u^a) • z = z := by
  apply Function.Embedding.ext
  intro i
  exact mem_fixed.mp (hz i)

theorem log_bound (hn : Room n) : log (multiplicity n : ℝ) ≤ 14 * (log n)^2 := by
  rw [multiplicity, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
  have h : (steps n : ℝ) ≤ 7 * log n := by
    have hb := Nat.ceil_lt_add_one (show 0 ≤ 6 * log n by have := hn.plus; positivity)
    unfold steps
    linarith only [hn.long, hb]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h hn.plus.le]

end Six.WalkLift
end
end

section
/- Six/WalkDecode.lean -/
/-! Decoding the two coset representatives from the two pointwise
tests in paper.tex 114–172, 2199–2207. -/
noncomputable section
namespace Six.WalkDecode
open Equiv Finset Real Babai.Alt Diameter250 Six.RouteCoset Six.WalkLift Six.CycleList
variable {n k : ℕ} {z : OnAlt.Vector n k} {s ρ : ℝ}
  {w a P Q U : A n} {S T : Finset (A n)}

def candidates (z : OnAlt.Vector n k) (s : ℝ) (w : A n) :=
  univ.filter fun g : A n => TraceFinal.D z g ≤ 200*s ∧ g*w = w*g

theorem separated (test : Test z s ρ) (hn : Room n) (hs : 0 < s) (hr : ρ ≤ 0.808)
    (w : A n) : CycleRead.Separated (view (candidates z s w)) := by
  intro f hf g hg hne
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
  have ha' : TraceFinal.D z a ≤ 200*s := (mem_filter.mp ha).2.1
  have hb' : TraceFinal.D z b ≤ 200*s := (mem_filter.mp hb).2.1
  have ht := test.agreements hn hs (a := a) (b := b)
    (by linarith only [ha',hs]) (by linarith only [hb',hs])
    (fun h => hne (congrArg Subtype.val h))
  rw [Fintype.card_fin]
  refine le_trans (Nat.mul_le_mul_left 5 (le_trans ?_ ht))
    (CycleStart.small hn (by linarith only [hr]))
  refine card_le_card ?_
  intro x hx
  exact mem_fixed.mpr (mem_filter.mp hx).2

abbrev Data (n : ℕ) := A n × A n × A n

def convert (a U : A n) (p : Data n) : CycleRead.Triple (Fin n) :=
  (((p.1 * a⁻¹)⁻¹).val,(p.2.1 * a⁻¹).val,(conjugate U p.2.2).val)

def masks (a P Q : A n) : CycleRead.Masks (Fin n) := ((a*Q).val,P.val)

theorem word (a P Q U : A n) (p : Data n) :
    CycleRead.word (masks a P Q) (convert a U p) = (masked a P Q U p).val := by
  unfold CycleRead.word convert masks masked
  simp only [← Subgroup.coe_inv, ← Subgroup.coe_mul, mul_assoc]


theorem belongs (ha : a ∈ S) (hS : ∀ g ∈ S, TraceFinal.D z g ≤ 100*s)
    {p : Data n} (hp : p ∈ triples w a S T) :
    (convert a U p).1 ∈ view (candidates z s w) ∧
    (convert a U p).2.1 ∈ view (candidates z s w) := by
  have hbound (g : A n) (hg : g ∈ slice w S a) : TraceFinal.D z (g * a⁻¹) ≤ 200*s := by
    refine (TraceFinal.D_mul z _ _).trans ?_
    rw [TraceFinal.D_inv]
    linarith only [hS a ha,hS g (mem_slice.mp hg).1]
  obtain ⟨h1,h2⟩ := commuters hp
  obtain ⟨hg,hp'⟩ := mem_product.mp hp
  have hh := (mem_product.mp hp').1
  exact ⟨mem_image_of_mem Subtype.val (show (p.1 * a⁻¹)⁻¹ ∈ candidates z s w from
    mem_filter.mpr ⟨mem_univ _, by rw [TraceFinal.D_inv]; exact hbound _ hg,h1⟩),
    mem_image_of_mem Subtype.val (show p.2.1 * a⁻¹ ∈ candidates z s w from
    mem_filter.mpr ⟨mem_univ _, hbound _ hh,h2⟩)⟩

structure Tests (n : ℕ) where
  first : Perm (Fin n) → Perm (Fin n) → Fin n → Fin n → Prop
  second : Perm (Fin n) → Fin n → Fin n → Prop

def hits (τ : Tests n) (a P Q U : A n) (p : Data n) : ℕ :=
  (CycleRead.letters τ.first τ.second (masks a P Q) (convert a U p)).card


/-- At any fixed pair of masks both commuters are functions of the
record. Representatives of nonempty fibres provide total decoders. -/
theorem reads (test : Test z s ρ) (hn : Room n) (hs : 0 < s) (hr : ρ ≤ 0.808)
    (ha : a ∈ S) (hS : ∀ g ∈ S, TraceFinal.D z g ≤ 100*s)
    {B : Finset (Data n)} (hB : B ⊆ triples w a S T)
    (τ : Tests n) (hh : ∀ p ∈ B, 3*n < 5 * hits τ a P Q U p) :
    Reads a P Q U B := by
  classical
  have choose (y : A n) : ∃ p : Data n, (∃ q ∈ B, masked a P Q U q = y) →
      p ∈ B ∧ masked a P Q U p = y := by
    by_cases h : ∃ q ∈ B, masked a P Q U q = y
    · obtain ⟨p,hp,he⟩ := h
      exact ⟨p,fun _ => ⟨hp,he⟩⟩
    · exact ⟨1,fun e => False.elim (h e)⟩
  choose f hf using choose
  refine ⟨fun y => (f y).2.1 * a⁻¹, fun y _ => ((f y).1 * a⁻¹)⁻¹, ?_⟩
  intro p hp
  let q := f (masked a P Q U p)
  have hq : q ∈ B ∧ masked a P Q U q = masked a P Q U p := hf _ ⟨p,hp,rfl⟩
  have he : convert a U q = convert a U p := by
    obtain ⟨h1,h2⟩ := belongs (U := U) ha hS (hB hq.1)
    obtain ⟨h3,h4⟩ := belongs (U := U) ha hS (hB hp)
    apply CycleRead.recover (separated test hn hs hr w) (first := τ.first)
      (second := τ.second) (m := masks a P Q) h1 h2 h3 h4
    · rw [Fintype.card_fin]; exact hh _ hq.1
    · rw [Fintype.card_fin]; exact hh _ hp
    · rw [word,word,hq.2]
  exact ⟨Subtype.ext (congrArg (fun t => t.2.1) he), Subtype.ext (congrArg Prod.fst he)⟩

end Six.WalkDecode
end
end

section
/- Six/WalkFreeze.lean -/
/-! From pointwise decoding and mean displacement to successful triples.
Paper.tex lines 2199–2231. The distribution of masks below is conditional
on a nonzero difference of exponents. The factor 10001/10000 pays for
discarding the zero difference in the displacement estimate. -/
noncomputable section
namespace Six.WalkFreeze

open Real Finset Babai.Alt Diameter250 RouteCoset WalkLift WalkDecode WalkState

variable {n k : ℕ} {z : OnAlt.Vector n k} {ord : Ordinary (A n)}
  {s t r ρ : ℝ} {w a P Q U : A n} {S T : Finset (A n)}

private theorem good_mass {ι : Type*} (I : Finset ι) (μ : ι → ℝ)
    (hμ : ∀ i ∈ I, 0 ≤ μ i) (h1 : ∑ i ∈ I, μ i = 1) (hn : 0 < (n:ℝ))
    (E : Finset (Fin n)) (he : 9*n ≤ 10*E.card) (Y : ι → Finset (Fin n))
    (hmiss : ∀ x ∈ E, ∑ i ∈ I, μ i * (if x ∈ Y i then 0 else 1) ≤ 2/1000000) :
    1 - 1/100000 ≤ ∑ i ∈ I, μ i * (if 3*n < 5*(Y i).card then 1 else 0) := by
  have expected : (∑ i ∈ I, μ i * ((E \ Y i).card : ℝ)) ≤ (n:ℝ) * (2/1000000) := by
    have h := sum_le_sum (s := E) hmiss
    rw [sum_comm] at h
    have he' : (E.card : ℝ) ≤ n := by exact_mod_cast card_le_univ E |>.trans_eq (Fintype.card_fin n)
    calc
      _ = ∑ i ∈ I, ∑ x ∈ E, μ i * (if x ∈ Y i then 0 else 1) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        have hs (x : Fin n) : (if x ∈ Y i then (0:ℝ) else 1) =
            (if x ∉ Y i then 1 else 0) := by by_cases h : x ∈ Y i <;> simp [h]
        have hf : E.filter (fun x => x ∉ Y i) = E \ Y i := by ext; simp
        simp_rw [hs]
        rw [← Finset.sum_filter,hf]
        simp
      _ ≤ ∑ _ ∈ E, (2:ℝ)/1000000 := h
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr


  have hpoint (i : ι) : (n:ℝ) / 4 - (n:ℝ) / 4 * (if 3*n < 5*(Y i).card then 1 else 0) ≤
      ((E \ Y i).card : ℝ) := by
    split
    · simp
    · rename_i hi
      rw [mul_zero,sub_zero,div_le_iff₀ (by norm_num)]
      have h : E.card ≤ (E \ Y i).card + (Y i).card := Finset.card_le_card_sdiff_add_card
      exact_mod_cast (show n ≤ (E \ Y i).card * 4 by omega)
  have h := (sum_le_sum (s := I) fun i hi => mul_le_mul_of_nonneg_left (hpoint i) (hμ i hi)).trans expected
  simp only [mul_sub, sum_sub_distrib] at h
  rw [← sum_mul, h1, one_mul] at h
  simp_rw [mul_left_comm (μ _) ((n:ℝ)/4)] at h
  rw [← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ hn
  linarith only [h,hn]

/-- A finite distribution of the two opening masks and the nonzero power.
The only probabilistic assumptions are individual reading error, the
ordinary length budget and the second moment of the recorded product. -/
structure Experiment (z : OnAlt.Vector n k) (ord : Ordinary (A n))
    (w a u : A n) (S T : Finset (A n)) (s t : ℝ) where
  ι : Type
  I : Finset ι
  μ : ι → ℝ
  nn : ∀ i ∈ I, 0 ≤ μ i
  mass : ∑ i ∈ I, μ i = 1
  P : ι → A n
  Q : ι → A n
  U : ι → A n
  nonzero : ∀ i ∈ I, ∃ l : ℕ, 1 ≤ l ∧ l ≤ 10000*n ∧ (U i = u^l ∨ U i = (u^l)⁻¹)
  tests : ι → Tests n
  E : Finset (Fin n)
  many : 9*n ≤ 10*E.card
  error : ∀ p ∈ triples w a S T, ∀ x ∈ E,
    ∑ i ∈ I, μ i * (if x ∈ CycleRead.letters (tests i).first (tests i).second
      (masks a (P i) (Q i)) (convert a (U i) p) then 0 else 1) ≤ 2/1000000
  length : ∀ i ∈ I, ∀ p ∈ triples w a S T,
    ord.L (record (P i) (Q i) (U i) p) ≤ ord.R * radiusSq s t 0.01
  energy : (∑ i ∈ I, μ i * ∑ p ∈ triples w a S T,
    TraceFinal.D z (record (P i) (Q i) (U i) p)^2) ≤
    (radiusSq s t (1/20000) * (10001/10000)) * ((triples w a S T).card : ℝ)

variable {u : A n} {v : ℝ}

def good (e : Experiment z ord w a u S T s t) (i : e.ι) :=
  (triples w a S T).filter fun p => 3*n < 5 * hits (e.tests i) a (e.P i) (e.Q i) (e.U i) p


theorem good_total (e : Experiment z ord w a u S T s t) (hn : Room n) :
    (1 - 1/100000) * ((triples w a S T).card : ℝ) ≤
      ∑ i ∈ e.I, e.μ i * ((good e i).card : ℝ) := by
  have h := sum_le_sum (s := triples w a S T) fun p hp =>
    good_mass e.I e.μ e.nn e.mass hn.pos e.E e.many
      (fun i => CycleRead.letters (e.tests i).first (e.tests i).second
        (masks a (e.P i) (e.Q i)) (convert a (e.U i) p)) (e.error p hp)
  rw [sum_const,nsmul_eq_mul,mul_comm,sum_comm] at h
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem retained (e : Experiment z ord w a u S T s t) (hn : Room n)
    (test : Test z v ρ) (hv : 0 < v) (hr : ρ ≤ 0.808)
    (ha : a ∈ S) (hmax : maxSlice w S = (slice w S a).card)
    (hS : ∀ g ∈ S, TraceFinal.D z g ≤ 100*v) (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t)
    {M : ℕ} (hM : 0 < M) (hlift : ∀ l : ℕ, 1 ≤ l → l ≤ 10000*n → Lifts w (u^l) T M)
    {R : Finset (A n)} (hR : ∀ g, WalkStabiliser.len (metric z ord) g ≤
      √(radiusSq s t 0.01) → g ∈ R) :
    WalkReading.Retained w S T R (log M - log (1/20000)) := by
  obtain ⟨hpos,hgap⟩ := radius_slack hs ht (τ := 0.01) (.inl ⟨hst,rfl⟩)
  have hg : radiusSq s t (1/20000) * (10001/10000) +
      radiusSq s t 0.01 * (1/100000 + 1/20000) ≤ radiusSq s t 0.01 := by
    linarith only [hgap,hpos]

  obtain ⟨i,hi,hgood⟩ := freeze e.I e.μ (triples w a S T) (good e)
    (fun i p => TraceFinal.D z (record (e.P i) (e.Q i) (e.U i) p)^2)
    e.nn e.mass (fun _ _ => filter_subset _ _) (fun _ _ _ _ => sq_nonneg _)
    (good_total e hn) e.energy hpos hg
  have hu : Lifts w (e.U i) T M := by
    obtain ⟨l,h1,h2,hl|hl⟩ := e.nonzero i hi
    · rw [hl]; exact hlift l h1 h2
    · rw [hl]; exact (hlift l h1 h2).invert
  refine ⟨a,e.P i,e.Q i,e.U i,M,1/20000,_,ha,hmax,hM,by norm_num,le_rfl,hu,?_,?_,hgood,?_⟩
  · exact reads test hn hv hr ha hS
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1) (e.tests i)
      (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2)
  · exact fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1
  · intro p hp
    obtain ⟨hp,hD⟩ := mem_filter.mp hp
    have hL := e.length i hi p (mem_filter.mp hp).1
    apply hR
    apply max_le
    · exact Real.le_sqrt_of_sq_le hD
    · apply Real.sqrt_le_sqrt
      change ord.L _ / ord.R ≤ _
      rw [div_le_iff₀ ord.pos,mul_comm]
      exact hL

end Six.WalkFreeze
end
end

section
/- Six/WalkBuild.lean -/
/-! Assemble the two reading inequalities, the six lifting inequalities and
the short power witness at every radius in the final walk.
Paper.tex lines 2193–2231 and 3244–3246. -/
noncomputable section
namespace Six.WalkBuild

open Real Babai.Alt Diameter250 RouteCoset WalkLift WalkState WalkFreeze WalkSupply
open BlockNext WalkSigned CostWalk

variable {n k : ℕ} {z : OnAlt.Vector n k} {ord : Ordinary (A n)}
  {s t v ρ : ℝ} {u w : A n}

abbrev ball (z : OnAlt.Vector n k) (ord : Ordinary (A n)) :=
  WalkStabiliser.ball (metric z ord)

def Samples (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (u w : A n) (v : ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, v / 10^70 ≤ s → s ≤ t → t ≤ 100*v →
    ∀ a ∈ ball z ord s, maxSlice w (ball z ord s) = (slice w (ball z ord s) a).card →
      Nonempty (Experiment z ord w a u (ball z ord s) (ball z ord t) s t)

def Small (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (u : A n) (v : ℝ) : Prop :=
  ∀ l : ℕ, 0 < l → l ≤ 10000*n → WalkStabiliser.len (metric z ord) (u^l) ≤ v / 10^80

theorem cost_bound {g : A n} (hg : g ∈ ball z ord s) (hs : s ≤ 100*v) :
    TraceFinal.D z g ≤ 100*v :=
  (le_max_left _ _).trans (((WalkStabiliser.mem_ball _).mp hg).trans hs)

theorem mult_pos (hn : Room n) : 0 < WalkLift.multiplicity n := by
  have : 0 < n := by have := hn.size; omega
  unfold WalkLift.multiplicity
  positivity

theorem Small.cost (hu : Small z ord u v) (hv : 0 < v) :
    ∀ l : ℕ, 0 < l → l ≤ 10000*n → TraceFinal.D z (u^l) ≤ v := by
  intro l hl hl'
  exact (le_max_left _ _).trans ((hu l hl hl').trans (div_le_self hv.le (by norm_num)))

variable {b' : ℕ}

theorem at_radii (hn : Room n) (hv : 0 < v) (test : Test z v ρ) (hr : ρ ≤ 0.808)
    (hu : Small z ord u v) (masks : Samples z ord u (u^b') v)
    (hm : ∀ p : ℕ, p.Prime → CycleInterval.threshold n ≤ (CycleRoots.mark (u.val^b') p).card)
    (hs : v / 10^70 ≤ s) (hst : s ≤ t) (ht : t ≤ 100*v)
    {r : ℝ} (hrp : 0 < r) (hR : radiusSq s t 0.01 ≤ r^2) :
    WalkReading.Retained (u^b') (ball z ord s) (ball z ord t) (ball z ord r)
      (log (WalkLift.multiplicity n : ℝ) - log (1/20000)) := by
  have sp : 0 < s := lt_of_lt_of_le (by positivity) hs
  obtain ⟨a,ha,hmax⟩ := maxSlice_attained (u^b')
    (show (ball z ord s).Nonempty from ⟨1,WalkStabiliser.ball_one _ sp.le⟩)
  obtain ⟨e⟩ := masks hs hst ht a ha hmax
  exact retained e hn test hv hr ha hmax
    (fun _ h => cost_bound h (hst.trans ht)) sp.le hst (sp.trans_le hst) (mult_pos hn)
    (fun _ hl hl' => test.lifts hn hv hr (fun _ h => cost_bound h ht) (hu.cost hv) hl hl' hm)
    (fun _ h => (WalkStabiliser.mem_ball _).mpr
      (h.trans (Real.sqrt_le_iff.mpr ⟨hrp.le,hR⟩)))
theorem scale_pos' (i j : Fin 4) (hv : 0 < v) : 0 < scale i j * v :=
  mul_pos (by linarith only [(BlockGrid.scale_bounds i j).1]) hv

theorem mono (j : Fin 4) (hs : 0 < s) : Monotone (radius j s) := by
  have hp := D_pos j
  have hd := d_pos j
  exact fun _ _ h => mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by positivity)

theorem low (i j : Fin 4) (hv : 0 < v) {x : ℝ} (hx : -100 ≤ x) :
    v / 10^70 ≤ radius j (scale i j * v) x := by
  refine le_trans ?_ (mono j (scale_pos' i j hv) hx)
  have h : 112 * D j * √(BlockNext.d j : ℝ) ≤ 20160 := by
    have hD : D j ≤ 15 := by fin_cases j <;> norm_num [D]
    have hd : √(BlockNext.d j : ℝ) ≤ 12 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
      have : (BlockNext.d j : ℝ) ≤ 128 := by exact_mod_cast d_le j
      linarith⟩
    have := D_pos j
    nlinarith [Real.sqrt_nonneg (BlockNext.d j)]
  have he : exp 100 ≤ 3^100 := by
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
  rw [radius,exp_neg,← div_eq_mul_inv,div_div]
  have hp := D_pos j
  have hd := d_pos j
  have hh := mul_le_mul h he (exp_pos _).le (by norm_num)
  have hc := mul_le_mul_of_nonneg_right (BlockGrid.scale_bounds i j).1 hv.le
  rw [le_div_iff₀ (by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_left hh hv.le,hv]

theorem high (i j : Fin 4) (hv : 0 < v) {x : ℝ} (hx : x ≤ log 112) :
    radius j (scale i j * v) x ≤ 100*v := by
  refine le_trans (mono j (scale_pos' i j hv) hx) ?_
  rw [radius_end]
  have hD : 1 ≤ D j := by fin_cases j <;> norm_num [D]
  have hd : 1 ≤ √(BlockNext.d j : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast d_pos j
  exact (div_le_self (scale_pos' i j hv).le (one_le_mul_of_one_le_of_one_le hD hd)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [(BlockGrid.scale_bounds i j).2]) hv.le)
theorem intervals (l : ℕ) (hl : l < 6) :
    0 ≤ log (WalkIntegral.A l) ∧ log (WalkIntegral.A l) ≤ log (b l) ∧ log (b l) ≤ log 112 := by
  obtain ⟨hp,hc,-⟩ := radii l hl
  have h := le_mul_of_one_le_left hp.le hc
  have hu : b l ≤ 112 := by interval_cases l <;> norm_num [b,c,WalkIntegral.A]
  exact ⟨log_nonneg (WalkStabiliser.A_ge _), log_le_log hp h,log_le_log (hp.trans_le h) hu⟩

theorem shift (j : Fin 4) (s x : ℝ) {a : ℝ} (ha : 0 < a) :
    radius j s (x + log a) = a * radius j s x := by
  rw [radius,radius,exp_add,exp_log ha]
  ring

theorem cost_long (j : Fin 4) (hs : 0 < s) (x : ℝ) (l : ℕ) (hl : l < 6) :
    radiusSq (radius j s (x + log (WalkIntegral.A l))) (radius j s (x + log (b l))) 0.01 ≤
      radius j s (x + log (long l)) ^ 2 := by
  obtain ⟨hp,hc,-⟩ := radii l hl
  have hc' : 0 < c l := zero_lt_one.trans_le hc
  have hb : 0 < b l := mul_pos hc' hp
  have hlong : 0 < long l := by unfold long; positivity
  rw [shift j s x hp, shift j s x hb, shift j s x hlong, long, b, radiusSq,
    mul_pow (1.42 * _ * _), mul_pow (1.42 * _),mul_pow (1.42 : ℝ), Real.sq_sqrt (by positivity)]
  have := radius_pos j hs x
  let y := WalkIntegral.A l * radius j s x
  linarith only [sq_nonneg y, sq_nonneg (c l * y), mul_nonneg hc'.le (sq_nonneg y)]
def loss (n : ℕ) := log (WalkLift.multiplicity n : ℝ) - log (1/20000)

theorem loss_nonneg (hn : Room n) : 0 ≤ loss n :=
  sub_nonneg.mpr (log_le_log (by norm_num)
    ((by norm_num : (1:ℝ)/20000 ≤ 1).trans (Nat.one_le_cast.mpr (mult_pos hn))))

theorem error (hn : Room n) {N : ℕ} (hN : 2000 * log n ^ 2 ≤ (N : ℝ)) :
    100 * (log 1000 + 6 * log (10000 * (WalkLift.multiplicity n : ℝ)) +
    6 * (loss n + 131072 * log (n:ℝ))) + 12 * loss n ≤ 0.004 * (N * log (n:ℝ)) := by
  have hM := mult_pos hn
  rw [log_mul (by norm_num) (by positivity),loss,log_div (by norm_num) (by norm_num),log_one]
  have h1 := log_le_sub_one_of_pos (show (0:ℝ) < 1000 by norm_num)
  have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 10000 by norm_num)
  have h3 := log_le_sub_one_of_pos (show (0:ℝ) < 20000 by norm_num)
  have L : 10^12 ≤ log n := by linarith only [hn.long]
  have L2 := mul_le_mul_of_nonneg_right L hn.plus.le
  have L3 := mul_le_mul_of_nonneg_right L (sq_nonneg (log n))
  linarith only [L,L2,L3,log_bound hn,h1,h2,h3,mul_le_mul_of_nonneg_right hN hn.plus.le]

theorem places (hn : Room n) {N : ℕ} {x : ℝ} {ν : A n → ℝ}
    (h : State z ord x v N ν) (hl : 0.524 ≤ ρ) :
    2000 * log n ^ 2 ≤ (nextSize (index x) ρ x N : ℝ) := by
  have hp : 0 < ρ := by linarith only [hl]
  have hx : 0 < x := by linarith only [h.ready.lower]
  have hb : 0 ≤ Block.beta (index x) ρ x := le_min (by positivity) (B_pos _).le
  have hm := BlockRound.block_mono_ceil (d_lt_M (index x)).le hb (sizes_step (index x) ρ x N)
  rw [sizes_base] at hm
  refine le_trans ?_ (Nat.cast_le.mpr hm)
  apply WalkMean.manyPlaces (by linarith only [hn.long]) h.ready.lower h.ready.pos
  rw [h.ready.level,Block.level,div_mul_cancel₀ _ hn.plus.ne']


set_option maxHeartbeats 360000 in
theorem reading (hn : Room n) {N : ℕ} {x R : ℝ} {ν : A n → ℝ}
    (h : State z ord x v N ν) (test : Test z v ρ) (hl : 0.524 ≤ ρ) (hr : ρ ≤ 0.808)
    (hv : 0 < v) {S : Finset (A n)} {a m : ℕ} (prep : CycleStart.Prepared S u R ρ a b' m)
    (hu : Small z ord u v) (masks : Samples z ord u (u^b') v) :
    Nonempty (WalkRun.Reading n (metric z ord) (index (BlockReady.target n x ρ N))
      (BlockReady.next_radius n x ρ N v) (nextSize (index x) ρ x N)) := by
  let i := index x
  let j := index (BlockReady.target n x ρ N)
  have hp := scale_pos' i j hv
  have hm : ∀ p : ℕ, p.Prime → CycleInterval.threshold n ≤ (CycleRoots.mark (u.val^b') p).card := by
    simpa only [Subgroup.coe_pow] using prep.setup.marks
  have mul_le (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 10000) :
      0 < l*a ∧ l*a ≤ 10000*n :=
    ⟨Nat.mul_pos hl prep.index_pos,Nat.mul_le_mul hl' prep.index_le⟩
  refine ⟨u^b',u,a,WalkLift.multiplicity n,loss n,loss n,fixed (u^a),
    peak_size hn (by rw [prep.witness]; exact prep.lower),mult_pos hn,fixed_tuples,
    ?_,?_,loss_nonneg hn,error hn (places hn h hl),?_,?_⟩
  · intro y hy l hl hl'
    obtain ⟨h1,h2⟩ := mul_le l hl hl'
    exact (hu _ h1 h2).trans (by linarith only [low i j hv hy.1,hv])
  · intro y hy l hl r hr' hr''
    obtain ⟨h1,h2⟩ := mul_le r hr' hr''
    obtain ⟨_,hA,hb⟩ := intervals l hl
    apply test.lifts hn hv hr _ (hu.cost hv) h1 h2 hm
    exact fun _ hg => cost_bound hg (high i j hv (by linarith only [hy.2,hA,hb]))
  · intro l hl y hy
    obtain ⟨ha,hb,hc⟩ := intervals l hl
    exact at_radii hn hv test hr hu masks hm
      (low i j hv (by linarith only [hy.1,ha]))
      (mono j hp (add_le_add_right hb _))
      (high i j hv (by linarith only [hy.2,hc]))
      (radius_pos j hp _) (cost_long j hp y l hl)
  · intro l hl y hy
    obtain ⟨ha,_,hc⟩ := intervals l hl
    exact at_radii hn hv test hr hu masks hm
      (low i j hv (by linarith only [hy.1,ha])) le_rfl
      (high i j hv (hy.2.trans hc)) (radius_pos j hp _)
      (by rw [shift j _ y (by norm_num)]; exact short_radius)

end Six.WalkBuild
end
end

section
/- Six/WalkSeed.lean -/
/-! The ordinary fixed-letter barrier supplies the filtered powers for
every subsequent reading in the large blocks. Paper.tex lines 3244–3246. -/

noncomputable section
namespace Six.WalkSeed

open Real Equiv Babai.Alt Diameter250 Vtlean.NonVN GroupDiameter OnAlt
open TraceFinal WalkState

variable {n k N : ℕ} {S : Finset (A n)} {V : Law (A n)} {u : A n}
  {z : OnAlt.Vector n k} {x s r t e d l W σ : ℝ} {ν : A n → ℝ}

def Third (S : Finset (A n)) : Prop :=
  ∀ g ∈ ball S ((n : ℝ) ^ (2.07 : ℝ)), g ≠ 1 →
    ((fixed g).card : ℝ) < (n : ℝ) ^ (0.5265 : ℝ)

theorem prepare (hn : Room n) (seed : SeedData S V u z) (cap : Third S) (hr : r ≤ 0.808) :
    ∃ a b m, CycleStart.Prepared S u ((n:ℝ)^(2.07:ℝ)) r a b m := by
  apply CycleStart.prepare_of_order hn (by linarith only [hr]) (by positivity) _
    seed.short seed.order
  · exact fun g hg hne => (cap g hg hne).trans_le
      (Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num : (0.5265 : ℝ) ≤ 804/1000))
  nth_rw 1 [← Real.rpow_one (n:ℝ)]
  rw [← Real.rpow_add hn.pos]
  exact Real.rpow_le_rpow_of_exponent_le hn.one.le (by norm_num)

theorem cheap (hn : Room n) (seed : SeedData S V u z)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (j : ℕ) :
    WalkStabiliser.len (metric z (ordinary hn gen)) (u^j) ≤
      6 * (1 + (j:ℝ) / cutoff n) := by
  have hc : 0 < (cutoff n:ℝ) := by exact_mod_cast cutoff_pos hn
  have hw : length S (u^j) ≤ (j:ℝ) * length S u := by
    induction j with
    | zero => simp [length_unit]
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (length_sub gen _ _).trans (add_le_add_left ih _)
  have hl : length S (u^j) / (n:ℝ)^(1.626:ℝ) ≤ (j:ℝ) / cutoff n := by
    rw [div_le_div_iff₀ (rpow_pos_of_pos hn.pos _) hc]
    linarith only [mul_le_mul_of_nonneg_right hw hc.le,
      mul_le_mul_of_nonneg_left (power_word hn gen seed.short) (Nat.cast_nonneg (α:=ℝ) j)]
  apply max_le (seed.powers j)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,hl.trans ?_⟩
  nlinarith [show 0 ≤ (j:ℝ) / cutoff n by positivity, sq_nonneg ((j:ℝ) / cutoff n)]
theorem cutoff_lower (hn : Room n) : (n:ℝ) ^ (0.55:ℝ) ≤ cutoff n := by
  have h := hn.power (x := 0.55) (y := 0.56) (by norm_num)
  have h1 := Nat.lt_floor_add_one ((n:ℝ)^(0.56:ℝ))
  have h2 := one_le_rpow hn.one.le (show (0:ℝ) ≤ 0.55 by norm_num)
  have h3 : 2 ≤ log n ^ 10 :=
    (by linarith only [hn.long] : 2 ≤ log n).trans
      (le_self_pow₀ (by linarith only [hn.long]) (by decide : (10 : ℕ) ≠ 0))
  unfold cutoff
  linarith only [h,h1,h2,mul_le_mul_of_nonneg_right h3 (by linarith only [h2] :
    0 ≤ (n:ℝ)^(0.55:ℝ))]

theorem small (hn : Room n) (seed : SeedData S V u z)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hs : (n:ℝ)^(0.71865:ℝ) ≤ s) :
    WalkBuild.Small z (ordinary hn gen) u s := by
  intro j _ hj
  have hc : 0 < (cutoff n:ℝ) := by exact_mod_cast cutoff_pos hn
  have hj' : (j:ℝ) / cutoff n ≤ 10000 * (n:ℝ)^(0.45:ℝ) := by
    rw [div_le_iff₀ hc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (cutoff_lower hn) (by positivity))
    rw [mul_assoc,← Real.rpow_add hn.pos,show (0.45:ℝ) + 0.55 = 1 by norm_num,rpow_one]
    exact_mod_cast hj
  have h1 := one_le_rpow hn.one.le (show (0:ℝ) ≤ 0.45 by norm_num)
  have h2 : (10:ℝ)^90 ≤ log n ^ 10 := by
    calc
      _ = ((10:ℝ)^9)^10 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [hn.long]) _
  have h3 := (mul_le_mul_of_nonneg_right h2 (rpow_pos_of_pos hn.pos (0.45:ℝ)).le).trans
    ((hn.power (y := 0.71865) (by norm_num)).trans hs)
  apply (cheap hn seed gen j).trans
  rw [le_div_iff₀ (by norm_num)]
  linarith only [hj',h1,h3]

theorem test (no : ¬ Hit z s r) : WalkLift.Test z s r :=
  fun g hne hg => lt_of_not_ge fun hf => no ⟨g,hne,hg,by
    have he : fixed g = Finset.univ.filter (fun i : Fin n => g.val i = i) := by
      ext y
      simp [mem_fixed]
    rwa [← he]⟩

theorem reading (hn : Room n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (seed : SeedData S V u z) (cap : Third S)
    (h : State z (ordinary hn gen) x s N ν) (ch : Choice n x s t r e d l W σ)
    (no : ¬ Hit z s r)
    (samples : ∀ a b m, CycleStart.Prepared S u ((n:ℝ)^(2.07:ℝ)) r a b m →
      WalkBuild.Samples z (ordinary hn gen) u (u^b) s) :
    ReadingAt z (ordinary hn gen) x s r N := by
  obtain ⟨a,b,m,p⟩ := prepare hn seed cap ch.limits.rho_high
  exact WalkBuild.reading hn h (test no) ch.limits.rho_low ch.limits.rho_high
    ((rpow_pos_of_pos hn.pos _).trans_le ch.large) p (small hn seed gen ch.large) (samples a b m p)

end Six.WalkSeed
end
end

section
/- Six/WalkMasks.lean -/
/-! Conditioning on two unequal power multipliers and averaging over
the two masks and the three conjugators (paper.tex 2199–2231). -/
noncomputable section
namespace Six.WalkMasks
open Finset Real Babai.Alt Diameter250 WalkAverage WalkState RouteCoset WalkDecode

abbrev J := Fin 10001
def all : Draw J := Draw.unif univ univ_nonempty
def pairs : Draw (J × J) := Draw.unif univ.offDiag
  (by exact ⟨(0,1),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,by decide⟩⟩)

theorem offdiag {α : Type} (S : Finset α) :
    S.offDiag ⊆ S ×ˢ S := fun _ hx =>
  mem_product.mpr ⟨(mem_offDiag.mp hx).1,(mem_offDiag.mp hx).2.1⟩

theorem pair_le (f : J × J → ℝ) (h : ∀ i, 0 ≤ f i) :
    pairs.avg f ≤ (10001/10000) * (all.prod all).avg f := by
  have hsub := offdiag (univ : Finset J)
  have hc := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => h i)
  rw [Draw.pair]
  simp only [Draw.avg,pairs,all,Draw.unif,offDiag_card,card_univ,Fintype.card_fin,← mul_sum]
  rw [sum_product] at hc
  norm_num [J] at hc ⊢
  linarith only [hc]

variable {G : Type} (p : Draw G)
abbrev Index (G : Type) := G × G × G × J × J
def draws : Draw (Index G) := p.prod (p.prod (p.prod pairs))

theorem expand (f : Index G → ℝ) :
    (draws p).avg f = p.avg (fun Q => p.avg (fun Y => p.avg (fun Z =>
      pairs.avg (fun ij => f (Q,Y,Z,ij))))) := by simp only [draws,Draw.pair]

theorem switch {α β : Type*} (a : Draw α) (b : Draw β) (f : α → β → ℝ) :
    a.avg (fun i => b.avg (fun j => f i j)) = b.avg (fun j => a.avg (fun i => f i j)) :=
  a.swap b f

theorem fail (f : Index G → ℝ) {c : ℝ}
    (h : ∀ ij ∈ pairs.I, ∀ Y, p.avg (fun Q => p.avg (fun Z => f (Q,Y,Z,ij))) ≤ c) :
    (draws p).avg f ≤ c := by
  rw [expand]
  simp only [switch p pairs]
  refine pairs.le_const fun ij hi => ?_
  rw [switch p p]
  exact p.le_const (fun Y _ => h ij hi Y)

theorem scale {α : Type*} (d : Draw α) (c : ℝ) (f : α → ℝ) :
    d.avg (fun i => c * f i) = c * d.avg f := by
  simp only [Draw.avg,mul_left_comm (d.μ _) c,← mul_sum]

theorem mono {α : Type*} (d : Draw α) {f g : α → ℝ} (h : ∀ i, f i ≤ g i) :
    d.avg f ≤ d.avg g := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i) (d.nn i hi)

theorem triples_avg (S T : Finset G) (hs : S.Nonempty) (ht : T.Nonempty)
    (f : G × G × G → ℝ) :
    ∑ i ∈ S ×ˢ (S ×ˢ T), f i =
      ((S ×ˢ (S ×ˢ T)).card : ℝ) *
        (Draw.unif S hs).avg (fun g => (Draw.unif S hs).avg (fun h =>
          (Draw.unif T ht).avg (fun x => f (g,h,x)))) := by
  have hs' := card_pos.mpr hs
  have ht' := card_pos.mpr ht
  simp only [sum_product,Draw.uniform_eq,← mul_sum,card_product,Nat.cast_mul]
  field_simp

theorem combine (S T : Finset G) (hs : S.Nonempty) (ht : T.Nonempty)
    (f : Index G → G × G × G → ℝ) {c : ℝ}
    (hn : ∀ i j, 0 ≤ f i j)
    (h : ∀ Q ∈ p.I, ∀ x ∈ T, let d := p.prod (Draw.unif S hs)
      d.avg (fun y => d.avg (fun z => all.avg (fun i => all.avg (fun j =>
        f (Q,y.1,z.1,i,j) (y.2,z.2,x))))) ≤ c) :
    (draws p).avg (fun i => ∑ j ∈ S ×ˢ (S ×ˢ T), f i j) ≤
      c * (10001/10000) * ((S ×ˢ (S ×ˢ T)).card : ℝ) := by
  simp only [triples_avg S T hs ht,scale]
  rw [mul_comm (c * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [expand]
  let b := Draw.unif T ht
  simp only [switch pairs (Draw.unif T ht),switch (Draw.unif S hs) (Draw.unif T ht),
    switch pairs (Draw.unif S hs)]
  apply p.le_const
  intro Q hQ
  simp only [switch p (Draw.unif T ht)]
  apply b.le_const
  intro x hx
  rw [mul_comm c]
  have hu := h Q hQ x hx
  simp only [Draw.pair] at hu
  conv_lhs =>
    arg 2; ext Y
    rw [switch p (Draw.unif S hs)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by norm_num))
  simp only [← scale]
  apply mono
  intro Y
  apply mono
  intro g
  apply mono
  intro Z
  apply mono
  intro r
  simpa only [Draw.pair,scale] using
    (pair_le (fun ij => f (Q,Y,Z,ij) (g,r,x)) (fun _ => hn _ _))

section Laws
variable {n k a : ℕ} {u w r : A n} {z : OnAlt.Vector n k}
  {ord : Ordinary (A n)} {s t v : ℝ} {p : Draw (A n)}

def power (u : A n) (a : ℕ) (i : J) := u^(i.val*a)
def diff (u : A n) (a : ℕ) (ij : J × J) := (power u a ij.1)⁻¹ * power u a ij.2
def output (u : A n) (a : ℕ) (i : Index (A n)) (p : Data n) :=
  record (i.2.1⁻¹ * i.2.2.1) i.1 (diff u a i.2.2.2) p

theorem difference (u : A n) (ha : 0 < a) (ha' : a ≤ n)
    {ij : J × J} (h : ij ∈ pairs.I) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 10000*n ∧ a ∣ l ∧ (diff u a ij = u^l ∨ diff u a ij = (u^l)⁻¹) := by
  have hj : ij.1.val ≠ ij.2.val := fun e => (mem_offDiag.mp h).2.2 (Fin.ext e)
  have hab (i j : J) (hij : i.val < j.val) :
      (power u a i)⁻¹ * power u a j = u^((j.val-i.val)*a) := by
    rw [power,power,inv_mul_eq_iff_eq_mul,← pow_add,← add_mul,
      Nat.add_sub_of_le hij.le]
  rcases lt_or_gt_of_ne hj with hij|hij
  · exact ⟨_,Nat.mul_pos (Nat.sub_pos_of_lt hij) ha,
      Nat.mul_le_mul (by omega : ij.2.val-ij.1.val ≤ 10000) ha',dvd_mul_left _ _,
      Or.inl (hab _ _ hij)⟩
  exact ⟨_,Nat.mul_pos (Nat.sub_pos_of_lt hij) ha,
    Nat.mul_le_mul (by omega : ij.1.val-ij.2.val ≤ 10000) ha',dvd_mul_left _ _,
    Or.inr (by rw [← hab _ _ hij,diff,mul_inv_rev,inv_inv])⟩

def Tiny (z : OnAlt.Vector n k) (ord : Ordinary (A n)) (p : Draw (A n)) (v : ℝ) : Prop :=
  ∀ Y ∈ p.I, WalkStabiliser.len (metric z ord) Y ≤ v / 10^80

theorem power_tiny (hu : WalkBuild.Small z ord u v) (hv : 0 < v)
    (ha' : a ≤ n) (i : J) : WalkStabiliser.len (metric z ord) (power u a i) ≤ v / 10^80 := by
  unfold power
  by_cases h : i.val * a = 0
  · rw [h,pow_zero]
    exact (WalkStabiliser.mem_ball _).mp (WalkStabiliser.ball_one _ (by positivity))
  exact hu _ (Nat.pos_of_ne_zero h) (Nat.mul_le_mul (by omega) ha')


theorem cost {g : A n} (h : WalkStabiliser.len (metric z ord) g ≤ s) :
    TraceFinal.D z g ≤ s := (le_max_left _ _).trans h

theorem cost_left (hp : Tiny z ord p v) (hv : 0 < v)
    (hs : v / 10^70 ≤ s) (hst : s ≤ t)
    {g Y : A n} (hg : g ∈ WalkBuild.ball z ord s) (hy : Y ∈ p.I) :
    TraceFinal.D z (Y*g) ≤ s + t/1000000 := by
  have h1 := cost (hp Y hy)
  have h2 := cost ((WalkStabiliser.mem_ball (metric z ord)).mp hg)
  exact (TraceFinal.D_mul z Y g).trans (by linarith only [hv,h1,h2,hs,hst])

theorem cost_right (hu : WalkBuild.Small z ord u v) (hp : Tiny z ord p v) (hv : 0 < v)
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
theorem energy (hu : WalkBuild.Small z ord u v) (hp : Tiny z ord p v) (hv : 0 < v)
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
end Laws
end Six.WalkMasks
end
end

section
/- Six/WalkOrdCost.lean -/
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
end
end
