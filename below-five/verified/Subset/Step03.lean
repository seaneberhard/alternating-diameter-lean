import Subset.Step02

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/BallRows.lean -/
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

end Diameter250.Faster.Independent.BallRows
end

/- Sharper/JointWords.lean -/
/-!
# The two forward words in a prefix row

Fix the underlying set P of the ordered prefix. First sample a uniform
u-set D above P and an independent word v of law μ. Resample the ball
word b over the restriction to vD. The two products bv and b'v are
coupled with their original forward law. The equality of their images
of i and j is precisely the event defining the prefix kernel, even on
the diagonal. This supplies the two marginal identities and the events
for the change of row coordinates in BallRows.CoupledRow.
-/

noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN
namespace Diameter250.Faster.Independent.JointWords
open BallSizes
variable {n : ℕ} {S B : Finset (A n)} {u : ℕ} {P : Finset (Fin n)}

/-- Express the auxiliary word law in the finite probability interface. -/
def words (μ : Babai.Law B) : Law (A n) :=
  Law.ofFinset B μ.weight (fun v _ => μ.weight_nonneg v) μ.sum_weight

lemma words_ex (μ : Babai.Law B) (f : A n → ℝ) : (words μ).ex f = μ.mean f :=
  (μ.weighted f).symm

/-- Product of the independent uniform ball word and the auxiliary word. -/
def forward (S : Finset (A n)) (μ : Babai.Law B) : Law (A n) :=
  (words μ).bind fun v => (unifOn (ball S (radius n)) ⟨1,one_ball _ _⟩).map fun b => b * v

lemma forward_ex (S : Finset (A n)) (μ : Babai.Law B) (f : A n → ℝ) :
    (forward S μ).ex f = (unifOn (ball S (BallSizes.radius n)) ⟨1,one_ball _ _⟩).ex
      (fun b => μ.mean fun v => f (b*v)) := by
  rw [forward, Law.ex_bind]
  simp only [Law.ex_map]
  rw [Law.ex_comm (words μ) _ (fun v b => f (b * v))]
  exact Law.ex_congr _ fun b => words_ex μ (fun v => f (b * v))

/-- The outer set may have any law for the marginal identities. -/
def draw (S : Finset (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n))) :
    Law (Finset (Fin n) × A n × A n × A n) :=
  ν.bind fun D => (words μ).bind fun v =>
    (BallRows.sample S (Nest.rename v.val D)).map fun t => (D,v,t)

lemma draw_map (S : Finset (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (q : A n × A n → A n)
    (hq : ∀ U, (BallRows.sample S U).map q = unifOn (ball S (radius n)) ⟨1,one_ball _ _⟩) :
    (draw S μ ν).map (fun o => q o.2.2 * o.2.1) = forward S μ := by
  rw [draw, Law.bind_map]
  refine Eq.trans ?_ (ν.bind_const (forward S μ))
  apply ν.bind_congr
  intro D
  rw [Law.bind_map]
  apply (words μ).bind_congr
  intro v
  exact congrArg (fun ρ : Law (A n) => ρ.map (fun b => b * v)) (hq (Nest.rename v.val D))

lemma draw_agrees (S : Finset (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (hν : ∀ D ∈ ν.support, P ⊆ D) :
    ∀ o ∈ (draw S μ ν).support, ∀ i ∈ P,
      (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i := by
  intro o ho
  obtain ⟨D,hD,hv⟩ := Law.mem_support_bind.mp ho
  obtain ⟨v,_,ht⟩ := Law.mem_support_bind.mp hv
  obtain ⟨t,hs,rfl⟩ := Law.mem_support_map.mp ht
  intro i hi
  have prop := Resample.on_letters (B := ball S (radius n)) ⟨1,one_ball _ _⟩
    (fun b : A n => b.val) (Nest.rename v.val D)
  exact ((prop.2.1 t hs).2.2 (v.val i) ((Nest.renamed_mem _ _ _).mpr (hν D hD hi)))

lemma draw_trans (S : Finset (A n)) (μ : Babai.Law B) (h : (above u P).Nonempty)
    (i j : Fin n) :
    BallRows.trans S μ u P i j = (draw S μ (unifOn (above u P) h)).pr
      (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  rw [BallRows.trans, NestedTest.actual, avg, draw, Law.pr_bind, ex_unifOn, ← inv_mul_eq_div]
  apply congrArg ((↑(above u P).card : ℝ)⁻¹ * ·)
  apply sum_congr rfl
  intro D _
  rw [Law.pr_bind, words_ex]
  apply μ.congr
  intro v _
  exact NestedTest.resample_eq (BallRows.sample S) i j (Nest.rename v.val D) v.val

theorem couple {S B : Finset (A n)} {u : ℕ} {P : Finset (Fin n)}
    (μ : Babai.Law B) (hp : P.card ≤ u) (hu : u ≤ n) :
    ∃ J : Law (Finset (Fin n) × A n × A n × A n),
      J.map (fun o => o.2.2.1 * o.2.1) = forward S μ ∧
      J.map (fun o => o.2.2.2 * o.2.1) = forward S μ ∧
      (∀ o ∈ J.support, ∀ i ∈ P, (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i) ∧
      ∀ i j : Fin n, BallRows.trans S μ u P i j =
        J.pr (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  have h := Nest.above_ready hp hu
  let ν := unifOn (above u P) h
  have both (U : Finset (Fin n)) := (Resample.on_letters (B := ball S (radius n))
    ⟨1,one_ball _ _⟩ (fun b : A n => b.val) U).1
  refine ⟨draw S μ ν, draw_map S μ ν Prod.fst (fun U => (both U).1),
    draw_map S μ ν Prod.snd (fun U => (both U).2), draw_agrees S μ ν ?_, draw_trans S μ h⟩
  intro D hD
  rw [support_unifOn] at hD
  exact (above_mem.mp hD).2

end Diameter250.Faster.Independent.JointWords
end

/- Sharper/TupleSpectrum.lean -/
/-!
# An attained gap on each tuple action

In Section 4 take X to be the ordered injective j-tuples, and W the
symmetric lazy walk. The Rayleigh maximum on the centred unit sphere
simultaneously gives a test for all centred functions at degree j and
a nonzero eigenfunction to split into rows. No laziness or strict gap
is assumed here. The variational proof uses the counting norm throughout.
-/

noncomputable section
open Real Finset Babai Babai.Alt
namespace Diameter250.Faster.Independent.TupleSpectrum

section Variational

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]
  {B : Finset G} {W : Babai.Law B}

private theorem sphere_nonempty (size : 2 ≤ Fintype.card X) :
    {f : X → ℝ | centered f ∧ energy f = 1}.Nonempty := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp size
  let u := fun x : X => (if x = a then (1:ℝ) else 0) - (if x = b then 1 else 0)
  have hu : centered u := by simp [centered, u, sum_sub_distrib]
  have he : 0 < energy u := by
    apply lt_of_lt_of_le _ (coord_sq u a)
    simp [u, hab]
  exact ⟨_, Babai.Law.normalize u hu he⟩

/-- Homogeneity extends the extremal bound to every centred vector. -/
private theorem homogeneous_bound {r : ℝ}
    (upper : ∀ g : X → ℝ, centered g → energy g = 1 → pairing g (W.act g) ≤ r)
    (g : X → ℝ) (hg : centered g) : pairing g (W.act g) ≤ r * energy g := by
  rcases (energy_nonneg g).eq_or_lt with e | e
  · have hz := energy_zero e.symm
    rw [hz]
    simp [pairing, energy]
  obtain ⟨ha, hb⟩ := Babai.Law.normalize g hg e
  have bound := upper _ ha hb
  have scale (a : ℝ) :
      pairing (fun x => a * g x) (W.act (fun x => a * g x)) =
        a ^ 2 * pairing g (W.act g) := by
    have step : W.act (fun x => a * g x) = fun x => a * W.act g x :=
      funext fun x => W.scale a (fun h => g (h • x))
    rw [step, pairing, pairing, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [scale, inv_pow, sq_sqrt e.le, inv_mul_le_iff₀ e, mul_comm] at bound
  exact bound

/-- At equality, perturb by an arbitrary centred direction. The linear
coefficient vanishes, so the centred residual is orthogonal to itself. -/
theorem eigen_of_equality {r : ℝ} {f : X → ℝ}
    (adj : ∀ u v : X → ℝ, pairing u (W.act v) = pairing (W.act u) v)
    (upper : ∀ g : X → ℝ, centered g → pairing g (W.act g) ≤ r * energy g)
    (hf : centered f) (tight : pairing f (W.act f) = r * energy f) :
    W.act f = r • f := by
  have polar (g : X → ℝ) (hg : centered g) : pairing (W.act f) g = r * pairing f g := by
    apply sub_eq_zero.mp
    apply linear_term (sub_nonneg.mpr (upper g hg))
    intro t
    have h := upper _ (hf.add_multiple hg t)
    rw [W.act_linear, energy_sum] at h
    have expand :
        pairing (fun x => f x + t * g x) (fun x => W.act f x + t * W.act g x) =
          pairing f (W.act f) + t * pairing f (W.act g) +
            t * pairing (W.act f) g + t ^ 2 * pairing g (W.act g) := by
      simp only [pairing, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [expand, tight, adj f g] at h
    linarith only [h]
  let z := fun x => W.act f x + (-r) * f x
  have hz : centered z := (W.act_centered hf).add_multiple hf (-r)
  have vanish : energy z = 0 := by
    have eq : pairing z z = pairing (W.act f) z - r * pairing f z := by
      simp only [z, pairing, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [← pairing_self, eq, polar z hz, sub_self]
  ext x
  have h := congrFun (energy_zero vanish) x
  change W.act f x + (-r) * f x = 0 at h
  change W.act f x = r * f x
  linarith only [h]

end Variational

variable {n : ℕ} {B : Finset (A n)}

/-- The optimal centred Rayleigh gap, attained by a nonzero eigenfunction.
Its sign and size can then be treated by the row induction in BallRows. -/
theorem exists_gap {X : Type} [Fintype X] [MulAction (A n) X] {W : Babai.Law B}
    (adj : ∀ f g : X → ℝ, Babai.pairing f (W.act g) = Babai.pairing (W.act f) g)
    (size : 2 ≤ Fintype.card X) :
    ∃ d : ℝ, (∀ f : X → ℝ, Babai.centered f →
        Babai.pairing f (W.act f) ≤ (1-d) * Babai.energy f) ∧
      ∃ f : X → ℝ, Babai.centered f ∧ f ≠ 0 ∧ W.act f = (1-d) • f := by
  have cont : Continuous (fun f : X → ℝ => pairing f (W.act f)) :=
    continuous_finsetSum _ fun x _ =>
      (continuous_apply x).mul ((continuous_apply x).comp W.act_continuous)
  obtain ⟨f, hf, hm⟩ :=
    compact_centered.exists_isMaxOn (sphere_nonempty size) cont.continuousOn
  have upper : ∀ g : X → ℝ, centered g → pairing g (W.act g) ≤
      pairing f (W.act f) * energy g :=
    homogeneous_bound fun g hg he => hm (show g ∈ {u : X → ℝ | centered u ∧ energy u = 1}
      from ⟨hg, he⟩)
  have nz : f ≠ 0 := by
    intro hz
    have e := hf.2
    simp [hz, energy] at e
  refine ⟨1 - pairing f (W.act f), ?_⟩
  rw [sub_sub_cancel]
  exact ⟨upper, f, hf.1, nz, eigen_of_equality adj upper hf.1 (by rw [hf.2, mul_one])⟩


end Diameter250.Faster.Independent.TupleSpectrum
end

/- Sharper/BuildWalk.lean -/
/-!
Section 4 of towards-five.tex. Apply build to m = law(bv) on the
enlarged ball containing the products. The walk W gives the weights for
CoupledRow and dominates the forward law m term by term. The same walk
in the Babai.Law interface gives w and its non-wait part v. Thus one can
use adjoint and waiting at every tuple length without changing the walk.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.BuildWalk

section Mix
variable {X : Type*}

/-- A fair bit chooses either of two laws. -/
def half (a b : Law X) : Law X :=
  (unif Bool).bind (fun i => if i then b else a)

theorem half_ex (a b : Law X) (f : X → ℝ) :
    (half a b).ex f = (a.ex f + b.ex f)/2 := by
  rw [half, Law.ex_bind, ex_unif_bool]
  rfl

theorem half_mass (a b : Law X) (x : X) :
    (half a b).mass x = (a.mass x + b.mass x)/2 := by
  unfold Law.mass Law.pr
  rw [half_ex]

theorem half_support {a b : Law X} {T : Finset X}
    (ha : a.support ⊆ T) (hb : b.support ⊆ T) :
    (half a b).support ⊆ T := by
  intro x hx
  obtain ⟨i,_,hi⟩ := Law.mem_support_bind.mp hx
  cases i
  · exact ha hi
  · exact hb hi

end Mix

section Walk
variable {G : Type*} [Group G] {S : Finset G} {R : ℝ}

/-- Make one forward draw or its inverse, with equal probabilities. -/
def moving (m : Law G) : Law G := half m (m.map fun h => h⁻¹)

/-- With probability one half the step is the identity. -/
def step (m : Law G) : Law G := half (Law.pure 1) (moving m)

theorem moving_ex (m : Law G) (f : G → ℝ) :
    (moving m).ex f = (m.ex f + m.ex (fun h => f h⁻¹))/2 := by
  rw [moving, half_ex, Law.ex_map]

theorem step_ex (m : Law G) (f : G → ℝ) :
    (step m).ex f = (f 1 + (moving m).ex f)/2 := by
  rw [step, half_ex, Law.ex_pure]

theorem reversible (m : Law G) (f : G → ℝ) :
    (step m).ex (fun h => f h⁻¹) = (step m).ex f := by
  simp only [step_ex, moving_ex, inv_one, inv_inv]
  rw [add_comm (m.ex fun h => f h⁻¹)]

theorem dominates (m : Law G) (h : G) : m.mass h ≤ 4 * (step m).mass h := by
  rw [step, half_mass, moving, half_mass]
  linarith only [(Law.pure (1 : G)).mass_nonneg h, (m.map fun g => g⁻¹).mass_nonneg h]

theorem moving_support {m : Law G} (hm : m.support ⊆ ball S R) :
    (moving m).support ⊆ ball S R := by
  apply half_support hm
  intro h hh
  obtain ⟨g,hg,rfl⟩ := Law.mem_support_map.mp hh
  exact mem_ball_inv (hm hg)

theorem step_support {m : Law G} (hm : m.support ⊆ ball S R) :
    (step m).support ⊆ ball S R := by
  classical
  refine half_support ?_ (moving_support hm)
  intro h hh
  rw [Law.mem_support, Law.mass_pure] at hh
  by_cases e : 1 = h
  · exact e ▸ one_ball S R
  simp [e] at hh

end Walk

variable {n p : ℕ} {S B : Finset (A n)} {R : ℝ}

/-- No extra word length is needed for inversion or a wait. -/
theorem build (m : Law (A n)) (_hR : 0 ≤ R) (hm : m.support ⊆ ball S R) :
    ∃ W : Law (A n), ∃ w v : Babai.Law (ball S R),
      (∀ f, W.ex f = w.mean f) ∧
      (∀ f, W.ex (fun h => f h⁻¹) = W.ex f) ∧
      (∀ h, m.mass h ≤ 4 * W.mass h) ∧
      (∀ f, w.mean f = (f 1 + v.mean f)/2) ∧
      (∀ f, v.mean f = (m.ex f + m.ex (fun h => f h⁻¹))/2) :=
  ⟨step m, (RandomPrefix.asMean (step m)).enlarge (step_support hm),
    (RandomPrefix.asMean (moving m)).enlarge (moving_support hm),
    fun _ => rfl, reversible m, dominates m, step_ex m, moving_ex m⟩

section Action

variable {G X : Type*} [Group G] [MulAction G X] [Fintype X]
  {T : Finset G} {w : Babai.Law T} {W : Law G}

/-- The correlation of f and the pullback of g by h. -/
def corr (f g : X → ℝ) (h : G) := ∑ x, f x * g (h • x)

theorem pairing_as_ex (same : ∀ f, W.ex f = w.mean f) (f g : X → ℝ) :
    Babai.pairing f (w.act g) = W.ex (corr f g) := by
  unfold corr
  rw [W.ex_sum univ (fun x h => f x * g (h • x))]
  unfold Babai.pairing
  refine sum_congr rfl fun x _ => ?_
  rw [W.ex_const_mul, same]
  rfl

theorem corr_inv (f g : X → ℝ) (h : G) : corr f g h⁻¹ = corr g f h := by
  unfold corr
  rw [← Equiv.sum_comp (MulAction.toPerm h : Equiv.Perm X) (fun x => f x * g (h⁻¹ • x))]
  refine sum_congr rfl fun x _ => ?_
  change f (h • x) * g (h⁻¹ • h • x) = g x * f (h • x)
  rw [inv_smul_smul, mul_comm]

/-- Reversibility is needed here, and no spectral information is used. -/
theorem self_adjoint (same : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f : G → ℝ, W.ex (fun h => f h⁻¹) = W.ex f)
    (f g : X → ℝ) :
    Babai.pairing f (w.act g) = Babai.pairing (w.act f) g := by
  rw [pairing_as_ex same, ← rev (corr f g)]
  have e : W.ex (fun h => corr f g h⁻¹) = W.ex (corr g f) :=
    W.ex_congr (corr_inv f g)
  rw [e, ← pairing_as_ex same]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end Action

theorem adjoint {w : Babai.Law B} {W : Law (A n)}
    (same : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f, W.ex (fun h => f h⁻¹) = W.ex f)
    (p : ℕ) (f g : Tuples n p → ℝ) :
    Babai.pairing f (w.act g) = Babai.pairing (w.act f) g :=
  self_adjoint same rev f g

theorem waiting {w v : Babai.Law B}
    (wait : ∀ f, w.mean f = (f 1 + v.mean f)/2)
    (p : ℕ) (f : Tuples n p → ℝ) (x : Tuples n p) :
    w.act f x = (f x + v.act f x)/2 := by
  unfold Babai.Law.act
  rw [wait, one_smul]


end Diameter250.Faster.Independent.BuildWalk
end

/- Sharper/Opening.lean -/
/-! Word radius, existence of extremal eigenvectors and two local conversions. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.Opening
open JointWords BallSizes

variable {n k : ℕ} {S B : Finset (A n)} {r H : ℝ}

theorem support {μ : Babai.Law (ball S r)} (hr : 0 ≤ r) :
    (forward S μ).support ⊆ ball S (radius n + r) := by
  classical
  intro g hg
  obtain ⟨v,hv,hprod⟩ := Law.mem_support_bind.mp hg
  obtain ⟨b,hb,rfl⟩ := Law.mem_support_map.mp hprod
  have hb' := (Finset.ext_iff.mp (support_unifOn (ball S (radius n)) ⟨1,one_ball _ _⟩) b).mp hb
  refine mem_ball_mul (by unfold radius; positivity) hr hb' ?_
  by_contra he
  apply Law.mem_support.mp hv
  have h := Law.mass_ofFinset (ball S r) μ.weight (fun v _ => μ.weight_nonneg v) μ.sum_weight v
  exact h.trans (if_neg he)

def Maximal (w : Babai.Law B) (k : ℕ) (d : ℝ) : Prop :=
  (∀ f : Tuples n k → ℝ, Babai.centered f →
    Babai.pairing f (w.act f) ≤ (1-d)*Babai.energy f) ∧
  ∃ f : Tuples n k → ℝ, Babai.centered f ∧ f ≠ 0 ∧ w.act f = (1-d) • f

theorem spectrum {w : Babai.Law B} {W : Law (A n)}
    (same : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f, W.ex (fun h => f h⁻¹) = W.ex f) :
    ∃ gap : ℕ → ℝ, ∀ k, 1 ≤ k → k < n → Maximal w k (gap k) := by
  have each : ∀ k : ℕ, ∃ d : ℝ, 1 ≤ k → k < n → Maximal w k d := by
    intro p
    by_cases good : 1 ≤ p ∧ p < n
    · have size : 2 ≤ Fintype.card (Tuples n p) := by
        rw [tuple_card]
        apply le_trans _ (Nat.pow_sub_le_descFactorial n p)
        exact (show 2 ≤ n+1-p by omega).trans (Nat.le_self_pow (by omega : p ≠ 0) _)
      obtain ⟨d,h⟩ := TupleSpectrum.exists_gap (BuildWalk.adjoint same rev p) size
      exact ⟨d, fun _ _ => h⟩
    · exact ⟨0,fun lo hi => (good ⟨lo,hi⟩).elim⟩
  exact Classical.axiomOfChoice each

/-- One application charges H once and only needs volume at the indicated radius. -/
theorem slow_level (hn : Room n) (hk : k+2 ≤ n) (hr : 0 < r) (hH : 0 ≤ H)
    (cap : volume S ((2*H+2)*r) ≤ H)
    (arrive : Babai.Reaches (ball S r) (Tuples n k)) :
    Level S ((repetitions n k:ℝ)*((2*H+2)*r)) k := by
  obtain ⟨μ,hμ⟩ := @Babai.local_mix (A n) _ (Tuples n k) _ S r _ H _ (transitive hk)
    hH hr cap arrive (repetitions n k)
  exact ⟨hk,μ,hμ.weaken (enough_steps (by have := hn.size;omega))⟩

theorem slow_twice (hn : Room n) (hk : k+2 ≤ n)
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hH : 0 ≤ H)
    (first : volume S ((2*H+2)*(n:ℝ)^2) ≤ H) (hr : 0 < r)
    (second : volume S ((2*H+2)*r) ≤ H)
    (pins : Level S ((repetitions n 2:ℝ)*((2*H+2)*(n:ℝ)^2)) 2 →
      Babai.Reaches (ball S r) (Tuples n k)) :
    Level S ((repetitions n k:ℝ)*((2*H+2)*r)) k :=
  slow_level hn hk hr hH second (pins
    (slow_level hn (by have := hn.size; omega) (by have := hn.pos; positivity) hH first
      (fixed_transport gen 2)))

end Diameter250.Faster.Independent.Opening
end
