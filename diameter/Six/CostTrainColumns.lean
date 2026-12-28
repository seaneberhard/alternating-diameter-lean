import Six.CostTrainData
import Six.CostSaving

/-! Align the columns of the training fee table with the radius thresholds in
the integrated saving, short-conjugates.tex, lines 1449–1451 and 3123–3159. -/
namespace Six.CostTrain

private def aligned : List Column → List (ℕ × ℕ) → Bool
  | [c], [] => decide (c.delta = 100 ∧ c.G = 1925 ∧ c.H = 123)
  | c :: v :: cs, (d, g) :: ps =>
    decide (c.delta < v.delta ∧ v.delta = d + 56 ∧ c.G = g * 100 ∧ c.H = 140) &&
      aligned (v :: cs) ps
  | _, _ => false

private theorem matched : aligned columns CostSaving.columns = true := by decide +kernel

private theorem ordered {c : Column} {cs : List Column} {ps : List (ℕ × ℕ)}
    (fit : aligned (c :: cs) ps = true) :
    ∀ w ∈ c :: cs, c.delta ≤ w.delta := by
  induction ps generalizing c cs with
  | nil =>
    cases cs with
    | nil => simp
    | cons _ _ => simp [aligned] at fit
  | cons dg ps ih =>
    obtain ⟨d,g⟩ := dg
    cases cs with
    | nil => simp [aligned] at fit
    | cons v cs =>
      rw [aligned, Bool.and_eq_true] at fit
      have h := (of_decide_eq_true fit.1).1
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact le_rfl
      · exact h.le.trans (ih fit.2 w hw)

/-- For the current log-radius x above the starting point, the largest
eligible threshold has precisely the G and H used by the charging proof. -/
def Eligible (cs : List Column) (ps : List (ℕ × ℕ)) (x : ℝ) (c : Column) : Prop :=
  c ∈ cs ∧ (c.delta:ℝ)/100 ≤ 0.56 + x ∧
  (∀ w ∈ cs, (w.delta:ℝ)/100 ≤ 0.56 + x → w.delta ≤ c.delta) ∧
  ((c.G:ℝ)/100, (c.H:ℝ)/10) = CostSaving.params ps x

private theorem select {c : Column} {cs : List Column} {ps : List (ℕ × ℕ)}
    (fit : aligned (c :: cs) ps = true) (x : ℝ) (lo : (c.delta:ℝ)/100 ≤ 0.56 + x) :
    ∃ w, Eligible (c :: cs) ps x w := by
  induction ps generalizing c cs with
  | nil =>
    cases cs with
    | cons _ _ => simp [aligned] at fit
    | nil =>
      rw [aligned] at fit
      obtain ⟨_, hG, hH⟩ := of_decide_eq_true fit
      exact ⟨c, by simp, lo, by simp, by norm_num [CostSaving.params, hG, hH]⟩
  | cons dg ps ih =>
    obtain ⟨d, g⟩ := dg
    cases cs with
    | nil => simp [aligned] at fit
    | cons v cs =>
      rw [aligned, Bool.and_eq_true] at fit
      obtain ⟨hcv, hd, hG, hH⟩ := of_decide_eq_true fit.1
      by_cases hx : x < (d:ℝ)/100
      · refine ⟨c, by simp, lo, ?_, ?_⟩
        · intro w hw he
          rcases List.mem_cons.mp hw with rfl | hw
          · exact le_rfl
          · have h := ordered fit.2 w hw
            rw [hd] at h
            rify at h
            linarith
        · rw [CostSaving.params, ite_eq_left hx, hG, hH]
          norm_num
      · have hv : (v.delta:ℝ)/100 ≤ 0.56 + x := by
          rw [hd]; push_cast; linarith
        obtain ⟨w, hw, low, highest, eq⟩ := ih fit.2 hv
        refine ⟨w, List.mem_cons_of_mem _ hw, low, ?_, ?_⟩
        · intro u hu he
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hcv.le.trans (ordered fit.2 w hw)
          · exact highest _ hu he
        · rw [CostSaving.params, ite_eq_right hx]
          exact eq

theorem eligible {x : ℝ} (hx : 0 ≤ x) :
    ∃ w, Eligible columns CostSaving.columns x w := by
  unfold columns
  apply select (by exact matched)
  norm_num
  linarith

end Six.CostTrain
