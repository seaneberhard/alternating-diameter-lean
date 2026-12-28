import Six.PromotionStop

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
  ∃ t : State, Good z ord t ∧ 3 ≤ t.r/q.r ∧ t.r/q.r ≤ M₀ ∧ q.k ≤ t.k ∧
    t.r/q.r ≤ (t.U/q.U)^((v.G:ℝ)/100) * (t.k/q.k)^((v.H:ℝ)/10)

/-- The input and output laws of a single training row. Every floor uses
the original tuple size t, even when the input law has a higher level. -/
def RowStep (z : OnAlt.Vector n j) (ord : WalkState.Ordinary (A n)) : Prop :=
  ∀ q : State, Good z ord q → q.U < (n:ℝ)^(0.0158:ℝ) → q.k ≤ q.U →
    M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) → ¬ Fixed z ord q.r →
    ∀ v, CostTrain.Selected n q v →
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
  | s, b, [] => decide (s = last ∧ b = 1220)
  | s, b, r :: rs => decide (s = r.s ∧ b = r.b) && joins last r.out r.c rs

private def lastScale (v : CostTrain.Column) : ℕ := if v.delta = 100 then 1145 else 1600

private theorem chains : CostTrain.columns.all (fun v =>
    joins (lastScale v) 300 1000 (CostTrain.tests v) &&
    decide (v.H = if v.delta = 100 then 123 else 140)) = true := by
  decide +kernel

private theorem chain (hv : v ∈ CostTrain.columns) :
    joins (lastScale v) 300 1000 (CostTrain.tests v) = true ∧
    v.H = if v.delta = 100 then 123 else 140 := by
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
    Gain z ord q v ∨ AtRow z ord q t (lastScale v) 1220 := by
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

/-- The factor 1.21999 includes the entire loss on rounding the tuple size. -/
theorem level_floor (hn : Room n) {t : ℕ} (lo : start n ≤ t)
    (up : (t:ℝ) ≤ (n:ℝ)^(0.0158:ℝ)) :
    let k := ⌊(1.22:ℝ) * t⌋₊
    t ≤ k ∧ k ≤ n ∧ 1.21999 * (t:ℝ) ≤ (k:ℝ) := by
  have hL : 100000 ≤ log (n:ℝ) := by linarith only [hn.long]
  have big : 100000 ≤ (t:ℝ) := by
    apply le_trans _ (Nat.cast_le.mpr lo)
    apply le_trans _ (start_sq n)
    exact hL.trans (le_self_pow₀ (by linarith only [hL]) (by decide))
  have hl : 1.21999 * (t:ℝ) ≤ (⌊(1.22:ℝ) * t⌋₊ : ℝ) := by
    linarith only [big, Nat.lt_floor_add_one ((1.22:ℝ) * t)]
  have hpow := hn.power (x := 0.0158) (y := 1) (by norm_num)
  rw [rpow_one] at hpow
  have hsmall : 1.22 ≤ log (n:ℝ)^10 :=
    le_trans (by linarith only [hL]) (le_self_pow₀ (by linarith only [hL]) (by decide))
  refine ⟨Nat.cast_le (α := ℝ) |>.mp (by linarith only [big,hl]), ?_, hl⟩
  apply (Nat.cast_le (α := ℝ)).mp
  exact (Nat.floor_le (by positivity : 0 ≤ (1.22:ℝ)*t)).trans
    ((mul_le_mul hsmall up (by positivity) (by positivity)).trans hpow)


private theorem final_factor (hv : v ∈ CostTrain.columns) :
    3 ≤ (lastScale v:ℝ)/100 ∧ (lastScale v:ℝ)/100 ≤ M₀ ∧
    (lastScale v:ℝ)/100 < (1.21999:ℝ)^((v.H:ℝ)/10) := by
  have h := power_stops.1
  rw [← Real.rpow_natCast] at h
  rw [(chain hv).2]
  unfold lastScale
  have h₂ := power_stops.2
  split_ifs <;> norm_num [M₀] at *
  exact h₂

private theorem terminal_gain (hn : Room n) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0158:ℝ)) (lev : q.k ≤ q.U)
    (hv : v ∈ CostTrain.columns) {t : ℕ} (low : start n ≤ t) (ht : q.k = (t:ℝ))
    (out : AtRow z ord q t (lastScale v) 1220) : Gain z ord q v := by
  let k := ⌊(1.22:ℝ) * t⌋₊
  obtain ⟨inc, cap, bound⟩ := level_floor hn low (ht ▸ (lev.trans small.le))
  have k_ge : q.k ≤ (k:ℝ) := ht.le.trans (Nat.cast_le.mpr inc)
  have ratio : 1.21999 ≤ (k:ℝ)/q.k := by rw [le_div_iff₀ q.hk, ht]; exact bound
  let s : ℝ := (lastScale v:ℝ)/100 * q.r
  obtain ⟨hlo, hhi, hpow⟩ := final_factor hv
  have hs : q.r ≤ s := le_mul_of_one_le_left q.hr.le (by linarith only [hlo])
  have he : q.U ≤ E z ord s := good.vol.le.trans (increasing q.hr.le hs)
  have hU : 1 ≤ (E z ord s / q.U) ^ ((v.G:ℝ)/100) :=
    Real.one_le_rpow ((one_le_div q.hU).mpr he) (by positivity)
  let q' : State := ⟨s, E z ord s, k, q.hr.trans_le hs, q.hU.trans_le he, q.hk.trans_le k_ge⟩
  have rad : q'.r/q.r = (lastScale v:ℝ)/100 := mul_div_cancel_right₀ _ q.hr.ne'
  obtain ⟨μ, acc⟩ := out
  rw [show ((1220:ℕ):ℝ)/1000 = 1.22 by norm_num] at acc
  have new : Good z ord q' :=
    ⟨good.size.trans hs, rfl, k, low.trans inc, cap, rfl, μ, acc⟩
  refine ⟨q', new, rad.ge.trans' hlo, rad.le.trans hhi, k_ge, ?_⟩
  rw [rad]
  have hpos := q.hk
  apply hpow.le.trans
  apply (Real.rpow_le_rpow (by norm_num) ratio (by positivity)).trans
  exact le_mul_of_one_le_left (by positivity) hU


/-- Iterate the twelve or thirteen training rows. An earlier state with the
required gain ends the iteration immediately. If every row supplies a law,
the final law itself gives the improved state. -/
theorem promote_of_rows (hn : Room n) (step : RowStep z ord) :
    ∀ q : State, Good z ord q → q.U < (n:ℝ)^(0.0158:ℝ) → q.k ≤ q.U →
    M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ) → ¬ Fixed z ord q.r →
    ∀ v, CostTrain.Selected n q v → (∀ b ∈ CostTrain.tests v, CostTrain.Valid v b) →
      Gain z ord q v := by
  intro q good small lev radius nofixed v sel fees
  obtain ⟨t, low, _, ht, μ, acc⟩ := good.law
  have current : AtRow z ord q t 300 1000 := by
    refine ⟨μ, ?_⟩
    rw [show ((1000:ℕ):ℝ)/1000 = 1 by norm_num, one_mul, Nat.floor_natCast]
    exact acc.enlarge q.hr.le (le_mul_of_one_le_left q.hr.le (by norm_num))
  have go (b : Row) (hb : b ∈ CostTrain.tests v)
      (cur : AtRow z ord q t b.s b.b) : Gain z ord q v ∨ AtRow z ord q t b.out b.c := by
    obtain ⟨ν, hν⟩ := cur
    exact step q good small lev radius nofixed v sel b hb (fees b hb) t ht ν hν
  rcases iterate go (CostTrain.tests v) (fun _ h => h) (chain sel.1).1 current with done | out
  · exact done
  · exact terminal_gain hn good small lev sel.1 low ht out

/-- Include both the volume bound on a good level and the independently
verified fee inequalities, requiring just the chosen column. -/
theorem promote (hn : Room n) (step : RowStep z ord) (good : Good z ord q)
    (small : q.U < (n:ℝ)^(0.0158:ℝ)) (radius : M₀*q.r ≤ (n:ℝ)^(0.71072:ℝ))
    (nofixed : ¬ Fixed z ord q.r) (sel : CostTrain.Selected n q v) : Gain z ord q v :=
  promote_of_rows hn step q good small (levels hn q good) radius nofixed v sel
    (CostTrain.all_fees v sel.1)

end Six.Training

#print axioms Six.Training.promote_of_rows
#print axioms Six.Training.promote
