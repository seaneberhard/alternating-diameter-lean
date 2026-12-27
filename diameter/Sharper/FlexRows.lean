import VariableRows

/-!
For Corollary 5.2 use η = (b-a)/2. The choice (b-a)(k-1) > 160
gives more than the 78 needed to retain the original row loss. Choose
k at least 600000 as well to use the same walk construction as Section 6.
Only the estimate on the proportion of exceptional prefixes changes.
The resampling, row coupling and uniform displacement estimate are those
of VariableRows. The more general step_power allows a different loss
when the exponent separating the two tuple lengths is very small.
-/
noncomputable section
open Real Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Diameter250.Faster.Independent.FlexRows
open RandomPrefix Exceptional VariableRows

variable {n k p t u : ℕ} {S B : Finset (A n)} {μ : Babai.Law B} {R η a : ℝ}

/-- Apply the nested-set estimate at a chosen error exponent a before
paying for the union over ordered pairs and the Markov threshold. -/
theorem few_power (hn : 16 ≤ n) (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u / (ball S R).card ≤ 1/6)
    (hk : 2 ≤ k) (kn : k+2 ≤ n) (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (low : a+4 ≤ 9*(k:ℝ))
    (price : 2*(a+5) ≤ ((k:ℝ)-1)*η) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-η)) :
    ((bad S R μ u p).card : ℝ) ≤ 84 * (n:ℝ)^(3-a) * Fintype.card (Tuples n p) := by
  have np : 0 < n := by omega
  have range : Nest.Range n k p u (k-1) := ⟨hn, kn, hp, pu, by omega, by omega⟩
  have rate := NestedTest.rate_bound np hk ratio low (by rwa [mul_comm η])
  have comp := fun x y => (NestedTest.comparison (sample S R)
    (fun c => (relative c).val) range mix x y).trans rate
  have haar := fun P (hP : P ∈ layer (Fin n) p) =>
    VariableRows.lower move hR len (by omega) matching P ((layer_mem.mp hP).le.trans pu.le)
  have base := exceptional_count np (show p ≤ n by omega) comp haar
  have eq : 42 * (n:ℝ)^3 * (2*(n:ℝ)^(-a)) = 84 * (n:ℝ)^(3-a) := by
    rw [sub_eq_add_neg, rpow_add (Nat.cast_pos.mpr np), rpow_ofNat]
    ring
  rw [eq] at base
  exact base

private theorem of_count {D d e : ℝ} (hn : 0 < n) (half : 2*p ≤ n) (hD : 0 ≤ D)
    (count : ((bad S R μ u p).card : ℝ) ≤ D * Fintype.card (Tuples n p))
    (hd : 0 ≤ d) (rows : Rows S R μ u p d e) :
    min (1/448) ((1-4*D)*d) ≤ e := by
  apply GapChain.either_row hd hD
  rcases rows with h | ⟨E,hE,iE,W,σ,U,x,eig,ne,prev,ang⟩
  · exact Or.inl h
  right
  have r := RowGap.exceptional_step (bad S R μ u p) W.mass_nonneg W.sum_mass
    eig ne hd prev (fun z hz nz => BallRows.defect hn
      (by rw [underlying_card]; exact half)
      (fun fail => hz (mem_filter.mpr ⟨mem_univ _,fail⟩)) (ang z nz)) count
  rwa [sub_sub_cancel] at r

/-- The cost is summable over all levels below n when a > 4. -/
theorem step_power (hn : 16 ≤ n) (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u / (ball S R).card ≤ 1/6)
    (hk : 2 ≤ k) (kn : k+2 ≤ n) (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (low : a+4 ≤ 9*(k:ℝ))
    (price : 2*(a+5) ≤ ((k:ℝ)-1)*η) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-η))
    {d e : ℝ} (hd : 0 ≤ d) (rows : Rows S R μ u p d e) :
    min (1/448) ((1-4*(84 * (n:ℝ)^(3-a)))*d) ≤ e :=
  of_count (by omega) (by omega) (by positivity)
    (few_power hn move hR len third matching hk kn mix hp pu low price ratio) hd rows

theorem few (hn : 16 ≤ n) (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u / (ball S R).card ≤ 1/6)
    (hk : 600000 ≤ k) (kn : k+2 ≤ n) (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (_hη : 0 < η)
    (price : 78 ≤ ((k:ℝ)-1)*η) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-η)) :
    ((bad S R μ u p).card : ℝ) ≤ 84 / (n:ℝ)^31 * Fintype.card (Tuples n p) := by
  have wide : 600000 ≤ (k:ℝ) := by exact_mod_cast hk
  have bound := few_power (a:=34) hn move hR len third matching (by omega) kn mix hp pu
    (by linarith only [wide]) (by linarith only [price]) ratio
  rw [show (3:ℝ)-34 = -31 by norm_num, rpow_neg (Nat.cast_nonneg n), rpow_ofNat,
    ← div_eq_mul_inv] at bound
  exact bound

theorem step (hn : 16 ≤ n) (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u / (ball S R).card ≤ 1/6)
    (hk : 600000 ≤ k) (kn : k+2 ≤ n) (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (hη : 0 < η)
    (price : 78 ≤ ((k:ℝ)-1)*η) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-η))
    {d e : ℝ} (hd : 0 ≤ d) (rows : Rows S R μ u p d e) :
    min (1/448) ((1-4*(84 / (n:ℝ)^31))*d) ≤ e :=
  of_count (by omega) (by omega) (by positivity)
    (FlexRows.few hn move hR len third matching hk kn mix hp pu hη price ratio) hd rows

/-- One estimate on the final length t suffices for the entire iteration. -/
theorem step_target (hn : 16 ≤ n) (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u / (ball S R).card ≤ 1/6)
    (hk : 600000 ≤ k) (kn : k+2 ≤ n) (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pt : p < t) (tu : t < u) (hη : 0 < η)
    (price : 78 ≤ ((k:ℝ)-1)*η) (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-η))
    {d e : ℝ} (hd : 0 ≤ d) (rows : Rows S R μ u p d e) :
    min (1/448) ((1-4*(84 / (n:ℝ)^31))*d) ≤ e :=
  FlexRows.step hn move hR len third matching hk kn mix hp (pt.trans tu) hη price
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr pt.le) (Nat.cast_nonneg u)).trans ratio)
    hd rows

end Diameter250.Faster.Independent.FlexRows
end
