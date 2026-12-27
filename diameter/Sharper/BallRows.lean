import FromGap
import RowGap
import Exceptional
import NestedTest
import RandomPrefix
import Resample
import Angle

/-! The concrete prefix kernel for the walk on Sean's word balls. -/
noncomputable section
open Real Finset Filter Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Diameter250.Faster.Independent.BallRows
open BallSizes RandomPrefix Exceptional
variable {n p u : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}

def sample (S : Finset (A n)) (U : Finset (Fin n)) : Law (A n × A n) :=
  Resample.joint (unifOn (ball S (radius n)) ⟨1,one_ball _ _⟩)
    (Resample.restrict (fun b : A n => b.val) U)

def trans (S : Finset (A n)) (μ : Babai.Law B) (u : ℕ) : Kernel n :=
  NestedTest.actual (sample S) (fun a => (relative a).val) μ u

lemma lower (hn : Room n) (move : NeedsMixing S)
    (bounds : Bounds S (radius n) (log (n:ℝ)) u)
    (P : Finset (Fin n)) (hp : P.card ≤ u) (x : Fin n) (hx : x ∉ P)
    (y : Fin n) (hy : y ∉ P) (ne : x ≠ y) :
    1 / (6 * (n:ℝ)) ≤ NestedTest.haar (sample S) (fun a => (relative a).val) u P x y := by
  have hu : u ≤ n := by have := bounds.third; omega
  have ballne : (ball S (radius n)).Nonempty := ⟨1, one_ball _ _⟩
  have prop := Resample.on_letters ballne (fun b : A n => b.val)
  refine resampled_lower (L:=sample S) (Nest.above_ready hp hu) ?_ ?_ ?_ hx hy ne
  · exact fun U _ a ha => ((prop U).2.1 a ha).2.2
  · intro U _ a ha diff
    obtain ⟨h1,h2,_⟩ := (prop U).2.1 a ha
    have pos : 0 ≤ radius n := by unfold radius; positivity
    have len := mem_ball_mul pos pos (mem_ball_inv h2) h1
    have r := (radii hn).2
    rw [two_mul] at r
    exact (move (relative a) (ball_mono r len)
      (fun e => diff (inv_mul_eq_one.mp e).symm)).le
  · rw [as_law (Nest.layer_ready hu)]
    apply Babai.Law.cap
    intro U hU
    have bound := (prop U).2.2.2
    rw [layer_mem.mp hU] at bound
    apply (bound.trans bounds.matching).trans
    rw [rpow_neg hn.pos.le, one_div]
    apply inv_anti₀ (by norm_num)
    exact (show 6 ≤ (n:ℝ) by exact_mod_cast (show 6 ≤ n by have := bounds.above; have := bounds.fit; omega)).trans
      (by rw [rpow_ofNat]; exact le_self_pow₀ hn.one.le (by decide))

def bad (S : Finset (A n)) (μ : Babai.Law B) (u p : ℕ) : Finset (Tuples n p) :=
  univ.filter fun z => fails (trans S μ u) (underlying z)

theorem few (hn : Room n) (move : NeedsMixing S)
    (bounds : Bounds S (radius n) (log (n:ℝ)) u)
    (mix : μ.Mixes (Tuples n 8000) (precision n 8000))
    (hp : 0 < p) (pt : p ≤ t n) :
    ((bad S μ u p).card : ℝ) ≤ 84 / (n:ℝ)^31 * Fintype.card (Tuples n p) := by
  have np : 0 < n := Nat.cast_pos.mp hn.pos
  obtain ⟨range,ratio⟩ := bounds.prefix_bounds p hp pt
  have comp := NestedTest.large_ball (sample S) (fun a => (relative a).val) range mix ratio
  have haar := fun P (hP : P ∈ layer (Fin n) p) => lower hn move bounds P
    ((layer_mem.mp hP).le.trans range.ab.le)
  have base := exceptional_count np (pt.trans bounds.threshold.le) comp haar
  have eq : 42 * (n:ℝ)^3 * (2*(n:ℝ)^(-(34:ℝ))) = 84 / (n:ℝ)^31 := by
    rw [rpow_neg hn.pos.le, rpow_ofNat]
    have nz := hn.pos.ne'
    field_simp
    ring
  rw [eq] at base
  exact base


/-- Coordinates for the two occurrences of a row at the same image prefix.
The identities, including the marginal and transition identities, are inputs. -/
def CoupledRow (T : Kernel n) (P : Finset (Fin n)) (W : Law (A n)) (angle : ℝ) : Prop :=
  ∃ (jointLaw : Law (Finset (Fin n) × A n × A n × A n)) (m : Law (A n))
    (w : ↥(Pᶜ) → ℝ) (y : A n → ↥(Pᶜ) → ℝ)
    (σ : (Finset (Fin n) × A n × A n × A n) → Equiv.Perm ↥(Pᶜ)),
    (∑ i, w i ^ 2) = 1 ∧ (∑ i, w i) = 0 ∧ (∀ h, ∑ i, y h i ^ 2 ≤ 1) ∧
    jointLaw.map (fun o => o.2.2.1 * o.2.1) = m ∧ jointLaw.map (fun o => o.2.2.2 * o.2.1) = m ∧
    (∀ o ∈ jointLaw.support, ∀ i, y (o.2.2.1 * o.2.1) i = y (o.2.2.2 * o.2.1) (σ o i)) ∧
    (∀ i j : ↥(Pᶜ), i ≠ j → T P i.val j.val = jointLaw.pr (fun o => σ o i = j)) ∧
    (∀ h, m.mass h ≤ 4 * W.mass h) ∧ W.ex (fun h => Angle.defect w (y h)) = angle

theorem defect {T : Kernel n} {P : Finset (Fin n)} {W : Law (A n)} {angle : ℝ}
    (hn : 0 < n) (hp : 2*P.card ≤ n)
    (good : ¬fails T P) (row : CoupledRow T P W angle) : 1 / 224 ≤ angle := by
  obtain ⟨jointLaw,m,w,y,σ,hw,hz,hy,left,right,same,law,dom,eq⟩ := row
  rw [← eq]
  refine Angle.good_row w y jointLaw (fun o => o.2.2.1 * o.2.1)
    (fun o => o.2.2.2 * o.2.1) m W σ (Nat.cast_pos.mpr hn) ?_ hw hz hy
    left right same ?_ dom
  · rw [Fintype.card_coe,card_compl,Fintype.card_fin]
    exact_mod_cast (show n ≤ 2*(n-P.card) by omega)
  · intro i j h
    rw [← law i j h]
    exact le_of_not_gt fun bad => good ⟨i.val,mem_compl.mp i.property,j.val,
      mem_compl.mp j.property,fun e => h (Subtype.ext e),bad⟩

/-- The spectral data to be supplied by splitting an eigenvector at p+1.
The prefix part either survives, or the remaining rows are centred. -/
def Rows (S : Finset (A n)) (μ : Babai.Law B) (u p : ℕ) (d e : ℝ) : Prop :=
  d ≤ e ∨ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (W : Law (A n)) (σ : A n → Equiv.Perm (Tuples n p))
    (U : A n → E →ₗᵢ[ℝ] E) (x : Tuples n p → E),
    RowGap.Eigen W.mass σ U x (1-e) ∧ (∃ i, x i ≠ 0) ∧ RowGap.Poincare W.mass σ d ∧
    ∀ z, x z ≠ 0 → CoupledRow (trans S μ u) (underlying z) W (RowGap.angular W.mass σ U x z)

theorem step (hn : Room n) (move : NeedsMixing S)
    (bounds : Bounds S (radius n) (log (n:ℝ)) u)
    (mix : μ.Mixes (Tuples n 8000) (precision n 8000))
    (hp : 0 < p) (pt : p ≤ t n) {d e : ℝ} (hd : 0 ≤ d) (rows : Rows S μ u p d e) :
    min (1/448) ((1-4*(84 / (n:ℝ)^31))*d) ≤ e := by
  apply GapChain.either_row hd (by positivity)
  rcases rows with h | ⟨E,hE,iE,W,σ,U,x,eig,ne,prev,ang⟩
  · exact Or.inl h
  right
  have r := RowGap.exceptional_step (bad S μ u p) W.mass_nonneg W.sum_mass
    eig ne hd prev (fun z hz nz => defect (Nat.cast_pos.mp hn.pos)
      (by rw [underlying_card]; have := bounds.fit; have := bounds.third; omega)
      (fun fail => hz (mem_filter.mpr ⟨mem_univ _,fail⟩)) (ang z nz))
    (few hn move bounds mix hp pt)
  rwa [sub_sub_cancel] at r


/-- Conditional final theorem. Opening and spectral-coordinate inputs are
spelled out separately. Neither is deduced from volume by this theorem. -/
theorem finish {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {S B : Finset (A n)} {μ : Babai.Law B}
      {W V : Babai.Law (ball S ((n:ℝ)^(351/100:ℝ)))} {gap : ℕ → ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    √(n:ℝ) * log (n:ℝ)^2 ≤ volume S (radius n) →
    μ.Mixes (Tuples n 8000) (precision n 8000) →
    δ ≤ gap 8000 →
    (∀ p, 8000 ≤ p → p < t n → 0 ≤ gap p →
      Rows S μ (grid n (log (n:ℝ))) p (gap p) (gap (p+1))) →
    (∀ (f : Tuples n (t n) → ℝ) x, W.act f x = (f x + V.act f x)/2) →
    (∀ f g : Tuples n (t n) → ℝ, Babai.pairing f (W.act g) = Babai.pairing (W.act f) g) →
    (∀ f : Tuples n (t n) → ℝ, Babai.centered f →
      Babai.pairing f (W.act f) ≤ (1-gap (t n)) * Babai.energy f) →
    diam S ≤ (n:ℝ)^5 := by
  let a := min δ (1/448) / 2
  filter_upwards [eventually_room, combine_five, eventually_log (4/a)] with n hn done big
  intro S B μ W V gap gen vol mix opening rows wait adj spec
  apply done gen
  intro move
  have bounds := BallSizes.large_ball hn vol
  have np : 0 < n := Nat.cast_pos.mp hn.pos
  have size : 8 * (84:ℝ) ≤ (n:ℝ)^30 :=
    (show 8 * (84:ℝ) ≤ (n:ℝ) by
      norm_num
      have := bounds.threshold.le
      have := bounds.above
      omega).trans (le_self_pow₀ hn.one.le (by decide))
  obtain ⟨pos,chain⟩ := GapChain.section_four hδ (by norm_num : (0:ℝ) ≤ 84) np
    bounds.above.le bounds.threshold.le size opening
    (fun p lo hi hd => step hn move bounds mix (by omega) hi.le hd (rows p lo hi hd))
  have one : a ≤ 1 := by unfold a; linarith only [min_le_right δ (1/448)]
  refine FromGap.from_gap hn pos one big vol (μ:=W)
    (EntryMix.damps_of_rayleigh (sub_nonneg.mpr one) adj (EntryMix.positive_of_wait wait) ?_)
  exact fun f hf => (spec f hf).trans (mul_le_mul_of_nonneg_right
    (sub_le_sub_left chain 1) (Babai.energy_nonneg _))

end Diameter250.Faster.Independent.BallRows
end
