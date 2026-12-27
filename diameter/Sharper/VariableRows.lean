import LargeBall

/-!
The row argument in Section 4 at a variable word radius and opening degree.
Take R to be the radius of the ball used for resampling and choose u so
that six times n^u fits inside its cardinality. For each prefix length p
between the opening degree k and the target degree, use step with the
same walk and the two successive maximal gaps. The factor 84/n^31 is
unchanged, so GapChain.section_four applies without any additional loss.
-/
noncomputable section
open Real Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Diameter250.Faster.Independent.VariableRows
open RandomPrefix Exceptional

variable {n k p u : ℕ} {S B : Finset (A n)} {μ : Babai.Law B} {R : ℝ}

def sample (S : Finset (A n)) (R : ℝ) (U : Finset (Fin n)) : Law (A n × A n) :=
  Resample.joint (unifOn (ball S R) ⟨1,one_ball _ _⟩)
    (Resample.restrict (fun b : A n => b.val) U)

def trans (S : Finset (A n)) (R : ℝ) (μ : Babai.Law B) (u : ℕ) : Kernel n :=
  NestedTest.actual (sample S R) (fun a => (relative a).val) μ u

def bad (S : Finset (A n)) (R : ℝ) (μ : Babai.Law B) (u p : ℕ) : Finset (Tuples n p) :=
  univ.filter fun z => fails (trans S R μ u) (underlying z)

lemma lower (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (hu : u ≤ n)
    (matching : (n:ℝ)^u / (ball S R).card ≤ 1/6)
    (P : Finset (Fin n)) (hp : P.card ≤ u) (x : Fin n) (hx : x ∉ P)
    (y : Fin n) (hy : y ∉ P) (ne : x ≠ y) :
    1 / (6 * (n:ℝ)) ≤ NestedTest.haar (sample S R) (fun a => (relative a).val) u P x y := by
  have ballne : (ball S R).Nonempty := ⟨1,one_ball _ _⟩
  have prop := Resample.on_letters ballne (fun b : A n => b.val)
  refine resampled_lower (L:=sample S R) (Nest.above_ready hp hu) ?_ ?_ ?_ hx hy ne
  · exact fun U _ a ha => ((prop U).2.1 a ha).2.2
  · intro U _ a ha diff
    obtain ⟨h1,h2,_⟩ := (prop U).2.1 a ha
    rw [two_mul] at len
    have bound := mem_ball_mul hR hR (mem_ball_inv h2) h1
    exact (move (relative a) (ball_mono len bound)
      (fun e => diff (inv_mul_eq_one.mp e).symm)).le
  · rw [as_law (Nest.layer_ready hu)]
    apply Babai.Law.cap
    intro U hU
    have bound := (prop U).2.2.2
    rw [layer_mem.mp hU] at bound
    exact bound.trans matching

/-- The two exposed images leave degree k-1 for the nested-set estimate.
At k = 600000 the saving (k-1)·3/40000 already exceeds 39. -/
theorem few (hn : 16 ≤ n) (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u / (ball S R).card ≤ 1/6)
    (hk : 600000 ≤ k) (kn : k+2 ≤ n)
    (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-(3/20000:ℝ))) :
    ((bad S R μ u p).card : ℝ) ≤ 84 / (n:ℝ)^31 * Fintype.card (Tuples n p) := by
  have np : 0 < n := by omega
  have range : Nest.Range n k p u (k-1) := ⟨hn,kn,hp,pu,by omega,by omega⟩
  have wide : 600000 ≤ (k:ℝ) := by exact_mod_cast hk
  have rate : Nest.rate n k p u (k-1) ≤ 2*(n:ℝ)^(-(34:ℝ)) :=
    NestedTest.rate_bound (k:=k) np (by omega) ratio
      (by linarith only [wide]) (by linarith only [wide])
  have comp := fun x y => (NestedTest.comparison (sample S R)
    (fun a => (relative a).val) range mix x y).trans rate
  have haar := fun P (hP : P ∈ layer (Fin n) p) =>
    lower move hR len (by omega) matching P ((layer_mem.mp hP).le.trans pu.le)
  have base := exceptional_count np (show p ≤ n by omega) comp haar
  have eq : 42 * (n:ℝ)^3 * (2*(n:ℝ)^(-(34:ℝ))) = 84 / (n:ℝ)^31 := by
    rw [rpow_neg (Nat.cast_nonneg n), rpow_ofNat]
    have nz : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr np).ne'
    field_simp
    ring
  rw [eq] at base
  exact base

/-- Data from the prefix part of the eigenvector or its centred rows. -/
def Rows (S : Finset (A n)) (R : ℝ) (μ : Babai.Law B) (u p : ℕ) (d e : ℝ) : Prop :=
  d ≤ e ∨ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (W : Law (A n)) (σ : A n → Equiv.Perm (Tuples n p))
    (U : A n → E →ₗᵢ[ℝ] E) (x : Tuples n p → E),
    RowGap.Eigen W.mass σ U x (1-e) ∧ (∃ i, x i ≠ 0) ∧ RowGap.Poincare W.mass σ d ∧
    ∀ z, x z ≠ 0 → BallRows.CoupledRow (trans S R μ u) (underlying z) W
      (RowGap.angular W.mass σ U x z)

theorem step (hn : 16 ≤ n) (move : NeedsMixing S) (hR : 0 ≤ R)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u / (ball S R).card ≤ 1/6)
    (hk : 600000 ≤ k) (kn : k+2 ≤ n)
    (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-(3/20000:ℝ)))
    {d e : ℝ} (hd : 0 ≤ d) (rows : Rows S R μ u p d e) :
    min (1/448) ((1-4*(84 / (n:ℝ)^31))*d) ≤ e := by
  apply GapChain.either_row hd (by positivity)
  rcases rows with h | ⟨E,hE,iE,W,σ,U,x,eig,ne,prev,ang⟩
  · exact Or.inl h
  right
  have np : 0 < n := by omega
  have r := RowGap.exceptional_step (bad S R μ u p) W.mass_nonneg W.sum_mass
    eig ne hd prev (fun z hz nz => BallRows.defect np
      (by rw [underlying_card]; omega)
      (fun fail => hz (mem_filter.mpr ⟨mem_univ _,fail⟩)) (ang z nz))
    (few hn move hR len third matching hk kn mix hp pu ratio)
  rwa [sub_sub_cancel] at r

end Diameter250.Faster.Independent.VariableRows
end
