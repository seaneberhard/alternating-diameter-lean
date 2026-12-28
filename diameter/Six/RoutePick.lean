import Six.RouteLayer

/-!
# Simultaneous choice of conjugators
Paper.tex lines 1877–1893 and 2380–2391. The four errors need only be
small in expectation separately at each level. No independence across
levels or between the error terms and the length cost is required.
-/

noncomputable section
namespace Six.RoutePick
open Real Finset Diameter250

variable {n h : ℕ} {I : Type} [Fintype I]

def Small (n h : ℕ) (p : RouteRec.Law I) (a : I → ℕ → ℝ) : Prop :=
  ∀ i ≤ h, (∀ j, 0 ≤ a j i) ∧ p.mean (fun j => a j i) ≤ 1 / (log (n:ℝ))^2

lemma small_div {p : RouteRec.Law I} {a : I → ℕ → ℝ} {T : ℝ} (ht : 0 < T)
    (ha : ∀ i ≤ h, (∀ j, 0 ≤ a j i) ∧ p.mean (fun j => a j i) ≤ T / (log (n:ℝ))^2) :
    Small n h p (fun j i => a j i / T) := by
  intro i hi
  obtain ⟨h0,hw⟩ := ha i hi
  refine ⟨fun j => div_nonneg (h0 j) ht.le, ?_⟩
  have hx : p.mean (fun j => a j i / T) = p.mean (fun j => a j i) / T := by
    simp only [RouteLaw.Law.mean, ← mul_div_assoc, sum_div]
  rw [hx, div_le_iff₀ ht]
  simpa only [div_mul_eq_mul_div, one_mul] using hw

private def total (h : ℕ) (a : I → ℕ → ℝ) (j : I) := ∑ i ∈ range (h+1), a j i

variable {p : RouteRec.Law I} {a : I → ℕ → ℝ}

private lemma Small.total_nonneg (ha : Small n h p a) (j : I) :
    0 ≤ total h a j := by
  exact sum_nonneg fun i hi => (ha i (Nat.le_of_lt_succ (mem_range.mp hi))).1 j

private lemma Small.le_total (ha : Small n h p a) (j : I) {i : ℕ} (hi : i ≤ h) :
    a j i ≤ total h a j := by
  exact single_le_sum (f := a j)
    (fun l hl => (ha l (Nat.le_of_lt_succ (mem_range.mp hl))).1 j)
    (mem_range.mpr (Nat.lt_succ_of_le hi))

private lemma Small.mean_total (ha : Small n h p a) (hn : Room n)
    (hl : (h:ℝ) ≤ log (n:ℝ)) : p.mean (total h a) ≤ 1/8 := by
  calc
    _ = ∑ i ∈ range (h+1), p.mean (fun j => a j i) := by
      simp only [RouteLaw.Law.mean, total, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _i ∈ range (h+1), 1 / (log (n:ℝ))^2 :=
      sum_le_sum (fun i hi => (ha i (Nat.le_of_lt_succ (mem_range.mp hi))).2)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_div_assoc,
        div_le_iff₀ (pow_pos hn.plus _)]
      nlinarith only [hl, hn.L, sq_nonneg (log (n:ℝ) - 8)]

private lemma exists_good (p : RouteRec.Law I) (f : I → ℝ) (h : p.mean f < 1) :
    ∃ j, 0 < p.mass j ∧ f j ≤ 1 := by
  by_contra! neg
  apply h.not_ge
  rw [← p.total]
  apply sum_le_sum
  intro j _
  rcases (p.nn j).eq_or_lt with e|e
  · rw [← e, zero_mul]
  · exact le_mul_of_one_le_right e.le (neg j e).le

theorem pick (hn : Diameter250.Room n) (hl : (h:ℝ) ≤ log (n:ℝ))
    (p : RouteRec.Law I) (a b c d : I → ℕ → ℝ) (cost : I → ℝ)
    (hcost : ∀ j, 0 ≤ cost j) (hcost' : p.mean cost ≤ 1/4)
    (ha : Small n h p a) (hb : Small n h p b) (hc : Small n h p c) (hd : Small n h p d) :
    ∃ j, 0 < p.mass j ∧ cost j ≤ 1 ∧
      ∀ i ≤ h, a j i ≤ 1 ∧ b j i ≤ 1 ∧ c j i ≤ 1 ∧ d j i ≤ 1 := by
  let f := fun j => cost j + total h a j + total h b j + total h c j + total h d j
  have hmean : p.mean f < 1 := by
    simp only [f, RouteLaw.Law.add]
    linarith only [hcost', ha.mean_total hn hl, hb.mean_total hn hl,
      hc.mean_total hn hl, hd.mean_total hn hl]
  obtain ⟨j,hj,hf⟩ := exists_good p f hmean
  unfold f at hf
  have c0 := hcost j
  have a0 := ha.total_nonneg j
  have b0 := hb.total_nonneg j
  have c1 := hc.total_nonneg j
  have d0 := hd.total_nonneg j
  refine ⟨j,hj,by linarith only [hf,a0,b0,c1,d0],?_⟩
  intro i hi
  exact ⟨(ha.le_total j hi).trans (by linarith only [hf,c0,b0,c1,d0]),
    (hb.le_total j hi).trans (by linarith only [hf,c0,a0,c1,d0]),
    (hc.le_total j hi).trans (by linarith only [hf,c0,a0,b0,d0]),
    (hd.le_total j hi).trans (by linarith only [hf,c0,a0,b0,c1])⟩

end Six.RoutePick
