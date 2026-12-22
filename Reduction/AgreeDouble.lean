import Reduction.AgreeGap

/-! Stronger doubling with a local logarithmic gap, and the direct
criterion using the fraction of agreeing pairs. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Agreement
open Classical Tails Rates
variable {n m d h : ℕ} {S J B : Finset (A n)} {μ : Law B}
    {D : Fin n → Finset (Fin n)} {s w H a r ρ ξ θ G L : ℝ}

open Decoder Overlap
variable {k : ℕ} {g : A n}

/-- All constants depend only on the agreement exponent a. The needed
logarithmic gap can be sublinear in the volume. -/
theorem doubling_gap (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ (C D δ : ℝ) (n₀ : ℕ), 1 < C ∧ 0 < D ∧ 0 < δ ∧
      ∀ {n k : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n},
        n₀ ≤ n → 0 ≤ r → start n ≤ k → (k:ℝ) ≤ (n:ℝ)^δ →
        ListData S r g → Level S r k →
        ClusterBound (ball S r) ((n:ℝ)^(1-a))
          (exp (volume S r - D * expense S r k)) → Level S (C*r) (2*k) := by
  obtain ⟨e,γ,t,h⟩ := limits_exist
  let η := min e (min (1/160000) (testRate a/640))
  have ep := h.ep
  have dp : 0 < testRate a := by unfold testRate exponent; positivity
  have pos : 0 < η := by unfold η; positivity
  have he : η ≤ e := min_le_left _ _
  obtain ⟨tiny,b⟩ := le_min_iff.mp
    (show η ≤ min (1/160000) (testRate a/640) from min_le_right _ _)
  have lim : Limits η γ t := ⟨h.gp,h.gs,h.tp,h.td,h.ts,pos,by linarith [h.base],
    by linarith [h.spike],by linarith [h.dense],by linarith [h.sparse]⟩
  obtain ⟨p,_,_,cost⟩ := choose_prices lim 0 0
  obtain ⟨n₀,ready⟩ := ready_eventually p 2
  obtain ⟨n₁,large⟩ := fixed_eventually (M:=8)
    (show 0 < a/3204 * (2/100) / 2 by positivity)
  let M : ℝ := Overlap.repetitions (η/4)
  have d0 := p.d0
  refine ⟨max 2 (M*(2*M+1)),gapCost η,p.δ/2,max n₀ n₁,
    lt_of_lt_of_le (by norm_num) (le_max_left _ _),gap_pos pos,by positivity,?_⟩
  intro n k S r g hn hr hk small lists base cap
  obtain ⟨n0,n1⟩ := max_le_iff.mp hn
  have ok := ready n n0
  obtain ⟨h4,rad⟩ := large n n1
  have hn1 : 1 ≤ n := by have := ok.large; omega
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn1
  have hL : 3 ≤ log (n:ℝ) := by
    have l := ok.scale
    norm_num at l
    linarith
  have low : 72 ≤ k := by
    have a : (3:ℝ)^4 ≤ (k:ℝ) := (pow_le_pow_left₀ (by norm_num) hL 4).trans
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk))
    exact_mod_cast (by linarith : (72:ℝ) ≤ k)
  have sq : (k:ℝ)^2 ≤ (n:ℝ)^p.δ := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) small 2).trans_eq ?_
    rw [sq,← rpow_add np,show p.δ/2+p.δ/2=p.δ by ring]
  have room : (k:ℝ) < (n:ℝ)^p.δ := by
    have kl : (72:ℝ) ≤ k := by exact_mod_cast low
    nlinarith only [kl,sq]
  have cfg := level_parameters lim cost hn1 (by omega) room base.1 ok.height
  exact (gap_step h4 low (by linarith) hr ha ha1 pos (by linarith) (by linarith)
    rad cfg hk lists base cap).radius (mul_le_mul_of_nonneg_right (le_max_right _ _) hr)

/-- Probability for two independent uniform words in the ball. -/
def pairProbability (S : Finset (A n)) (r a : ℝ) : ℝ :=
  pairCount (ball S r) ((n:ℝ)^(1-a)) / ((ball S r).card:ℝ)^2

/-- An averaged agreement test is sufficient. -/
theorem doubling_pairs (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ (C D δ : ℝ) (n₀ : ℕ), 1 < C ∧ 0 < D ∧ 0 < δ ∧
      ∀ {n k : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n},
        n₀ ≤ n → 0 ≤ r → start n ≤ k → (k:ℝ) ≤ (n:ℝ)^δ →
        ListData S r g → Level S r k →
        pairProbability S r a ≤ exp (-D * expense S r k) →
        Level S (C*r) (2*k) := by
  obtain ⟨C,D,δ,n₀,hc,hd,hδ,run⟩ := doubling_gap ha ha1
  refine ⟨C,2*D,δ,n₀,hc,by positivity,hδ,?_⟩
  intro n k S r g hn hr hk small lists base pairs
  refine run hn hr hk small lists base (cluster_of_pairs (exp_pos _).le ?_)
  have bp := Vtlean.NonVN.card_pos S r
  refine ((div_le_iff₀ (pow_pos bp 2)).mp pairs).trans_eq ?_
  have e : ((ball S r).card:ℝ) = exp (volume S r) := (exp_log bp).symm
  rw [e,← exp_nat_mul,← exp_nat_mul,← exp_add]
  congr 1
  push_cast
  ring

end Babai.Alt.Agreement
end
