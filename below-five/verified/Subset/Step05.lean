import Subset.Step04

/-!
# Extract from Adam Thomas’s tuple proof

Adapted from diameter/Sharper, commit 68f4ee8c7e0fc3012fe56fd63432316b473a3ac4.
The accompanying extraction script checks the original source hashes.
-/

/- Sharper/VariableRows.lean -/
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

/- Sharper/VariableWalk.lean -/
/-!
The walk of §4 with independent choices of the ball radius R and the radius r
of the initial law. Instantiate of_level with the grid size u at radius R,
the requested tuple length t and the pointwise law obtained from the opening
gap. One step costs R+r. No symmetry is assumed of the initial law.

The two draws in couple use the same v and agree on its image of the sampled
set. Their common marginal is the forward law before inserting the half wait.
This allows the same maximal gaps to be used in every step of the induction.
-/

noncomputable section
open Real Filter Finset Babai.Alt Babai.Cube Vtlean.NonVN

namespace Diameter250.Faster.Independent.VariableWalk
open JointWords (words words_ex)
open Opening (Maximal spectrum)
open IdentifyRow

variable {n p k t u : ℕ} {S B C : Finset (A n)} {P : Finset (Fin n)} {R r : ℝ}

/-- Product of the independent uniform ball word and the auxiliary word. -/
def forward (S : Finset (A n)) (R : ℝ) (μ : Babai.Law B) : Law (A n) :=
  (words μ).bind fun v => (unifOn (ball S R) ⟨1,one_ball _ _⟩).map fun b => b * v

lemma forward_ex (S : Finset (A n)) (R : ℝ) (μ : Babai.Law B) (f : A n → ℝ) :
    (forward S R μ).ex f = (unifOn (ball S R) ⟨1,one_ball _ _⟩).ex
      (fun b => μ.mean fun v => f (b*v)) := by
  rw [forward, Law.ex_bind]
  simp only [Law.ex_map]
  rw [Law.ex_comm (words μ) _ (fun v b => f (b * v))]
  exact Law.ex_congr _ fun b => words_ex μ (fun v => f (b * v))

/-- The outer set may have any law for the marginal identities. -/
def draw (S : Finset (A n)) (R : ℝ) (μ : Babai.Law B) (ν : Law (Finset (Fin n))) :
    Law (Finset (Fin n) × A n × A n × A n) :=
  ν.bind fun D => (words μ).bind fun v =>
    (VariableRows.sample S R (Nest.rename v.val D)).map fun t => (D,v,t)

lemma draw_map (S : Finset (A n)) (R : ℝ) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (q : A n × A n → A n)
    (hq : ∀ U, (VariableRows.sample S R U).map q = unifOn (ball S R) ⟨1,one_ball _ _⟩) :
    (draw S R μ ν).map (fun o => q o.2.2 * o.2.1) = forward S R μ := by
  rw [draw, Law.bind_map]
  refine Eq.trans ?_ (ν.bind_const (forward S R μ))
  apply ν.bind_congr
  intro D
  rw [Law.bind_map]
  apply (words μ).bind_congr
  intro v
  exact congrArg (fun ρ : Law (A n) => ρ.map (fun b => b * v)) (hq (Nest.rename v.val D))

lemma draw_agrees (S : Finset (A n)) (R : ℝ) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (hν : ∀ D ∈ ν.support, P ⊆ D) :
    ∀ o ∈ (draw S R μ ν).support, ∀ i ∈ P,
      (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i := by
  intro o ho
  obtain ⟨D,hD,hv⟩ := Law.mem_support_bind.mp ho
  obtain ⟨v,_,ht⟩ := Law.mem_support_bind.mp hv
  obtain ⟨t,hs,rfl⟩ := Law.mem_support_map.mp ht
  intro i hi
  have prop := Resample.on_letters (B := ball S R) ⟨1,one_ball _ _⟩
    (fun b : A n => b.val) (Nest.rename v.val D)
  exact ((prop.2.1 t hs).2.2 (v.val i) ((Nest.renamed_mem _ _ _).mpr (hν D hD hi)))

lemma draw_trans (S : Finset (A n)) (R : ℝ) (μ : Babai.Law B) (h : (above u P).Nonempty)
    (i j : Fin n) :
    VariableRows.trans S R μ u P i j = (draw S R μ (unifOn (above u P) h)).pr
      (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  rw [VariableRows.trans, NestedTest.actual, avg, draw, Law.pr_bind, ex_unifOn, ← inv_mul_eq_div]
  apply congrArg ((↑(above u P).card : ℝ)⁻¹ * ·)
  apply sum_congr rfl
  intro D _
  rw [Law.pr_bind, words_ex]
  apply μ.congr
  intro v _
  exact NestedTest.resample_eq (VariableRows.sample S R) i j (Nest.rename v.val D) v.val

theorem couple (μ : Babai.Law B) (hp : P.card ≤ u) (hu : u ≤ n) :
    ∃ J : Law (Finset (Fin n) × A n × A n × A n),
      J.map (fun o => o.2.2.1 * o.2.1) = forward S R μ ∧
      J.map (fun o => o.2.2.2 * o.2.1) = forward S R μ ∧
      (∀ o ∈ J.support, ∀ i ∈ P, (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i) ∧
      ∀ i j : Fin n, VariableRows.trans S R μ u P i j =
        J.pr (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  have h := Nest.above_ready hp hu
  let ν := unifOn (above u P) h
  have both (U : Finset (Fin n)) := (Resample.on_letters (B := ball S R)
    ⟨1,one_ball _ _⟩ (fun b : A n => b.val) U).1
  refine ⟨draw S R μ ν, draw_map S R μ ν Prod.fst (fun U => (both U).1),
    draw_map S R μ ν Prod.snd (fun U => (both U).2), draw_agrees S R μ ν ?_, draw_trans S R μ h⟩
  intro D hD
  rw [support_unifOn] at hD
  exact (above_mem.mp hD).2

theorem support {μ : Babai.Law (ball S r)} (hR : 0 ≤ R) (hr : 0 ≤ r) :
    (forward S R μ).support ⊆ ball S (R+r) := by
  classical
  intro g hg
  obtain ⟨v,hv,hprod⟩ := Law.mem_support_bind.mp hg
  obtain ⟨b,hb,rfl⟩ := Law.mem_support_map.mp hprod
  have hb' := (Finset.ext_iff.mp (support_unifOn (ball S R) ⟨1,one_ball _ _⟩) b).mp hb
  refine mem_ball_mul hR hr hb' ?_
  by_contra he
  apply Law.mem_support.mp hv
  have h := Law.mass_ofFinset (ball S r) μ.weight (fun v _ => μ.weight_nonneg v) μ.sum_weight v
  exact h.trans (ite_eq_right he)

theorem make_rows {μ : Babai.Law B} {W : Law (A n)} {w : Babai.Law C}
    (agree : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f, W.ex (fun h => f h⁻¹) = W.ex f)
    (dom : ∀ h, (forward S R μ).mass h ≤ 4 * W.mass h)
    (hp : p ≤ u) (hu : u < n) {d e : ℝ}
    (prev : Maximal w p d) (curr : Maximal w (p+1) e) :
    VariableRows.Rows S R μ u p d e := by
  obtain ⟨f,hf,ne,he⟩ := curr.2
  rcases SplitEigen.split W w agree rev prev.1 f hf ne he (by omega) with h |
    ⟨row,nonzero,off,center,coord⟩
  · exact Or.inl h
  let x : Tuples n p → E n := fun z => WithLp.toLp 2 (row z)
  right
  refine ⟨E n, inferInstance, inferInstance, W, act, rot, x, ?_, ?_,
    PrefixVariance.poincare agree prev.1 (by omega) (fun _ _ => rfl), ?_⟩
  · intro z
    ext i
    let ev : E n →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin n => ℝ) i
    change ev (∑ h, W.mass h • rot h (x ((act h).symm z))) = ev ((1-e) • x z)
    rw [map_sum,map_smul]
    simp only [map_smul,smul_eq_mul]
    have h := coord z i
    rw [Law.ex_eq_sum_mass] at h
    exact h
  · obtain ⟨z,i,h⟩ := nonzero
    exact ⟨z,fun q => h (congrArg (fun y : E n => y i) q)⟩
  · intro z nz
    obtain ⟨J,left,right,same,kernel⟩ := couple (S:=S) (R:=R) (P:=Exceptional.underlying z) μ
      (by rw [Exceptional.underlying_card]; exact hp) hu.le
    exact identify (T:=VariableRows.trans S R μ u) (x:=x) off center nz J _ W
      left right same kernel dom

/-- There is no further asymptotic restriction on n. The lower bound on k
already covers the fixed numerical losses in the row induction. -/
theorem damps (hk : 600000 ≤ k) (kn : k+2 ≤ n) (kt : k < t) (tu : t < u)
    (third : 3*u ≤ n) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (len : 2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2)) (move : NeedsMixing S)
    (matching : (n:ℝ)^u / (ball S R).card ≤ 1/6)
    (ratio : (t:ℝ)/u ≤ (n:ℝ)^(-15/100000:ℝ)) (level : Level S r k) :
    ∃ w : Babai.Law (ball S (R+r)), w.Damps (Tuples n t) ((1-1/896)^2) := by
  obtain ⟨_,μ,mix⟩ := level
  obtain ⟨W,w,v,same,rev,dom,wait,moving⟩ :=
    BuildWalk.build _ (add_nonneg hR hr) (support (μ:=μ) hR hr)
  obtain ⟨gap,best⟩ := spectrum same rev
  have first : 1/8 ≤ gap k := by
    have ep : precision n k ≤ 3/4 :=
      (precision_small (by omega) (by omega)).trans (by norm_num)
    rw [show (1/8:ℝ) = (1-3/4)/2 by norm_num]
    exact OpenGap.le_gap
      (OpenGap.opening_of_damps (by norm_num : (0:ℝ) ≤ 3/4) (mix.weaken ep).damps
        (forward_ex S R μ) wait moving) (best k (by omega) (by omega)).2
  have size : 8 * (84:ℝ) ≤ (n:ℝ)^30 :=
    (show 8 * (84:ℝ) ≤ (n:ℝ) by norm_num; omega).trans
      (le_self_pow₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by decide))
  have rows (p : ℕ) (kp : k ≤ p) (pt : p < t) (hd : 0 ≤ gap p) :
      min (1/448) ((1-4*(84 / (n:ℝ)^31))*gap p) ≤ gap (p+1) := by
    have rat : (p:ℝ)/u ≤ (n:ℝ)^(-(3/20000:ℝ)) := by
      rw [show -(3/20000:ℝ) = -15/100000 by norm_num]
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr pt.le) (Nat.cast_nonneg u)).trans ratio
    exact VariableRows.step (by omega) move hR len third matching hk kn mix (by omega)
      (pt.trans tu) rat hd (make_rows same rev dom (by omega) (by omega)
        (best p (by omega) (by omega)) (best (p+1) (by omega) (by omega)))
  have chain := (GapChain.section_four (by norm_num : (0:ℝ) < 1/8)
    (by norm_num : (0:ℝ) ≤ 84) (by omega) kt.le (by omega) size first rows).2
  have lower : 1/896 ≤ gap t :=
    (show (1:ℝ)/896 ≤ min (1/8) (1/448)/2 by norm_num).trans chain
  refine ⟨w, EntryMix.damps_of_rayleigh (by norm_num : (0:ℝ) ≤ 1-1/896)
    (BuildWalk.adjoint same rev t) (EntryMix.positive_of_wait (BuildWalk.waiting wait t)) ?_⟩
  intro f hf
  exact ((best t (by omega) (by omega)).1 f hf).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left lower 1) (Babai.energy_nonneg f))

theorem of_level : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {k t u : ℕ} {R r : ℝ},
    600000 ≤ k → k+2 ≤ n → k < t → t < u → 3*u ≤ n → 0 ≤ R → 0 ≤ r →
    2*R ≤ (n:ℝ)^4/(12800*log (n:ℝ)^2) → NeedsMixing S →
    (n:ℝ)^u / (ball S R).card ≤ 1/6 → (t:ℝ)/u ≤ (n:ℝ)^(-15/100000:ℝ) →
    Level S r k →
    ∃ w : Babai.Law (ball S (R+r)), w.Damps (Tuples n t) ((1-1/896)^2) := by
  apply Filter.Eventually.of_forall
  intro n S k t u R r
  exact damps

end Diameter250.Faster.Independent.VariableWalk
end

/- Sharper/WeightedBase.lean -/
/-!
The kernel used in the weighted row argument. The first law is arbitrary.
Keeping the auxiliary draw outermost makes the prefix coupling explicit.
-/
noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical

namespace Diameter250.Faster.Independent.WeightedBase
open RandomPrefix Exceptional

variable {n : ℕ} {B : Finset (A n)}

def forward (b : Law (A n)) (μ : Babai.Law B) : Law (A n) :=
  (JointWords.words μ).bind fun v => b.map fun g => g * v

def trans (b : Law (A n)) (μ : Babai.Law B) (u : ℕ) : Kernel n :=
  NestedTest.actual
    (fun U => Resample.joint b (Resample.restrict (fun g : A n => g.val) U))
    (fun a => (relative a).val) μ u

def bad (b : Law (A n)) (μ : Babai.Law B) (u p : ℕ) : Finset (Tuples n p) :=
  univ.filter fun z => fails (trans b μ u) (underlying z)

/-- Data for a consecutive pair of maximal gaps. The eigenvector either
has a nonzero prefix projection or yields centred rows with a common coupling. -/
def Rows (b : Law (A n)) (μ : Babai.Law B) (u p : ℕ) (d e : ℝ) : Prop :=
  d ≤ e ∨ ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (W : Law (A n)) (σ : A n → Equiv.Perm (Tuples n p))
    (U : A n → E →ₗᵢ[ℝ] E) (x : Tuples n p → E),
    RowGap.Eigen W.mass σ U x (1-e) ∧ (∃ i, x i ≠ 0) ∧ RowGap.Poincare W.mass σ d ∧
    ∀ z, x z ≠ 0 → BallRows.CoupledRow (trans b μ u) (underlying z) W
      (RowGap.angular W.mass σ U x z)


end Diameter250.Faster.Independent.WeightedBase
end

/- Sharper/WeightedCouple.lean -/
/-!
Weighted resampling for the prefix step of smaller-balls.
The pair is drawn on the restriction to vD. Both products with the
same auxiliary word v have law bV₁ and agree on the prescribed prefix.
Neither a bound on the largest atom of b nor symmetry is needed here.
-/

noncomputable section
open Real Finset Babai.Alt Babai.Cube Vtlean.NonVN
namespace Diameter250.Faster.Independent.WeightedCouple
open JointWords (words words_ex)

variable {n u : ℕ} {B : Finset (A n)} {P : Finset (Fin n)}

/-- The outer set may have any law for the marginal identities. -/
def draw (b : Law (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n))) :
    Law (Finset (Fin n) × A n × A n × A n) :=
  ν.bind fun D => (words μ).bind fun v =>
    (WeightedLetters.sample b (Nest.rename v.val D)).map fun t => (D,v,t)

lemma draw_map (b : Law (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (q : A n × A n → A n)
    (hq : ∀ U, (WeightedLetters.sample b U).map q = b) :
    (draw b μ ν).map (fun o => q o.2.2 * o.2.1) = WeightedBase.forward b μ := by
  rw [draw, Law.bind_map]
  refine Eq.trans ?_ (ν.bind_const (WeightedBase.forward b μ))
  apply ν.bind_congr
  intro D
  rw [Law.bind_map]
  apply (words μ).bind_congr
  intro v
  exact congrArg (fun ρ : Law (A n) => ρ.map (fun g => g * v)) (hq (Nest.rename v.val D))

lemma draw_agrees (b : Law (A n)) (μ : Babai.Law B) (ν : Law (Finset (Fin n)))
    (hν : ∀ D ∈ ν.support, P ⊆ D) :
    ∀ o ∈ (draw b μ ν).support, ∀ i ∈ P,
      (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i := by
  intro o ho
  obtain ⟨D,hD,hv⟩ := Law.mem_support_bind.mp ho
  obtain ⟨v,_,ht⟩ := Law.mem_support_bind.mp hv
  obtain ⟨t,hs,rfl⟩ := Law.mem_support_map.mp ht
  intro i hi
  exact (WeightedLetters.support b (Nest.rename v.val D) t hs).2.2 (v.val i)
    ((Nest.renamed_mem _ _ _).mpr (hν D hD hi))

lemma draw_trans (b : Law (A n)) (μ : Babai.Law B) (h : (above u P).Nonempty)
    (i j : Fin n) :
    WeightedBase.trans b μ u P i j = (draw b μ (unifOn (above u P) h)).pr
      (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  rw [WeightedBase.trans, NestedTest.actual, avg, draw, Law.pr_bind, ex_unifOn, ← inv_mul_eq_div]
  apply congrArg ((↑(above u P).card : ℝ)⁻¹ * ·)
  apply sum_congr rfl
  intro D _
  rw [Law.pr_bind, words_ex]
  apply μ.congr
  intro v _
  exact NestedTest.resample_eq (WeightedLetters.sample b) i j (Nest.rename v.val D) v.val

/-- One joint law realizes the common marginal and every entry of the prefix kernel. -/
theorem couple (b : Law (A n)) (μ : Babai.Law B) (hp : P.card ≤ u) (hu : u ≤ n) :
    ∃ J : Law (Finset (Fin n) × A n × A n × A n),
      J.map (fun o => o.2.2.1 * o.2.1) = WeightedBase.forward b μ ∧
      J.map (fun o => o.2.2.2 * o.2.1) = WeightedBase.forward b μ ∧
      (∀ o ∈ J.support, ∀ i ∈ P, (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val i) ∧
      ∀ i j : Fin n, WeightedBase.trans b μ u P i j =
        J.pr (fun o => (o.2.2.1 * o.2.1).val i = (o.2.2.2 * o.2.1).val j) := by
  have h := Nest.above_ready hp hu
  let ν := unifOn (above u P) h
  refine ⟨draw b μ ν, draw_map b μ ν Prod.fst (fun U => (WeightedLetters.coupling b U).1),
    draw_map b μ ν Prod.snd (fun U => (WeightedLetters.coupling b U).2),
    draw_agrees b μ ν ?_, draw_trans b μ h⟩
  intro D hD
  rw [support_unifOn] at hD
  exact (above_mem.mp hD).2

end Diameter250.Faster.Independent.WeightedCouple
end

/- Sharper/WeightedRows.lean -/
/-!
The row construction of §4 for a weighted first factor. Its distribution
enters only through domination of the forward law and the coupled draws.
-/

noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN

namespace Diameter250.Faster.Independent.WeightedRows
open Opening (Maximal)
open IdentifyRow

variable {n p u : ℕ} {B C : Finset (A n)}

theorem make_rows {b : Law (A n)} {μ : Babai.Law B} {W : Law (A n)} {w : Babai.Law C}
    (agree : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f, W.ex (fun h => f h⁻¹) = W.ex f)
    (dom : ∀ h, (WeightedBase.forward b μ).mass h ≤ 4 * W.mass h)
    (hp : p ≤ u) (hu : u < n) {d e : ℝ}
    (prev : Maximal w p d) (curr : Maximal w (p+1) e) :
    WeightedBase.Rows b μ u p d e := by
  obtain ⟨f,hf,ne,he⟩ := curr.2
  rcases SplitEigen.split W w agree rev prev.1 f hf ne he (by omega) with h |
    ⟨row,nonzero,off,center,coord⟩
  · exact Or.inl h
  let x : Tuples n p → E n := fun z => WithLp.toLp 2 (row z)
  right
  refine ⟨E n, inferInstance, inferInstance, W, act, rot, x, ?_, ?_,
    PrefixVariance.poincare agree prev.1 (by omega) (fun _ _ => rfl), ?_⟩
  · intro z
    ext i
    let ev : E n →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin n => ℝ) i
    change ev (∑ h, W.mass h • rot h (x ((act h).symm z))) = ev ((1-e) • x z)
    rw [map_sum,map_smul]
    simp only [map_smul,smul_eq_mul]
    have h := coord z i
    rw [Law.ex_eq_sum_mass] at h
    exact h
  · obtain ⟨z,i,h⟩ := nonzero
    exact ⟨z,fun q => h (congrArg (fun y : E n => y i) q)⟩
  · intro z nz
    obtain ⟨J,left,right,same,kernel⟩ := WeightedCouple.couple (P:=Exceptional.underlying z) b μ
      (by rw [Exceptional.underlying_card]; exact hp) hu.le
    exact identify (T:=WeightedBase.trans b μ u) (x:=x) off center nz J _ W
      left right same kernel dom


end Diameter250.Faster.Independent.WeightedRows
end

/- Sharper/WeightedLower.lean -/
/-!
The weighted Haar estimate for the prefix argument in Section 4.
The diagonal probability is averaged over all u-sets, before the
prefix is specified. An upper bound on the atom masses yields one
sufficient estimate for this average.
-/

noncomputable section
open Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Diameter250.Faster.Independent.WeightedLower
open RandomPrefix WeightedLetters

variable {n u : ℕ} {m : ℝ}

theorem lower_of_diagonal (b : Law (A n)) (hu : u ≤ n)
    (diag : avg (layer (Fin n) u) (fun U => (sample b U).pr (fun p => p.1 = p.2)) ≤ 1/6)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (P : Finset (Fin n)) (hp : P.card ≤ u) (x : Fin n) (hx : x ∉ P)
    (y : Fin n) (hy : y ∉ P) (ne : x ≠ y) :
    1 / (6 * (n:ℝ)) ≤ NestedTest.haar (sample b) (fun a => (relative a).val) u P x y := by
  refine resampled_lower (L := sample b) (Nest.above_ready hp hu) ?_ ?_ diag hx hy ne
  · exact fun U _ a ha => (WeightedLetters.support b U a ha).2.2
  · intro U _ a ha diff
    obtain ⟨h₁,h₂,_⟩ := WeightedLetters.support b U a ha
    have hm := moving a.1 h₁ a.2 h₂ diff
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5), mul_comm] at hm
    change n ≤ 5 * (a.2⁻¹ * a.1).val.support.card
    exact_mod_cast hm

theorem lower (b : Law (A n)) (hu : u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (P : Finset (Fin n)) (hp : P.card ≤ u) (x : Fin n) (hx : x ∉ P)
    (y : Fin n) (hy : y ∉ P) (ne : x ≠ y) :
    1 / (6 * (n:ℝ)) ≤ NestedTest.haar (sample b) (fun a => (relative a).val) u P x y := by
  refine lower_of_diagonal b hu ?_ moving P hp x hx y hy ne
  rw [as_law (Nest.layer_ready hu)]
  apply Babai.Law.cap
  intro U hU
  have h := (WeightedLetters.on_letters b m bound U).2.2.2
  rw [layer_mem.mp hU] at h
  exact h.trans matching

end Diameter250.Faster.Independent.WeightedLower
end

/- Sharper/FlexRows.lean -/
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

/- Sharper/WeightedStep.lean -/
/-!
Weighted resampling in the variable-exponent row argument.
The atom bound and the separation of distinct supporting words enter
only through the Haar lower bound. The nested-set comparison and the
exceptional-row estimate have the same constants as in FlexRows.
-/

noncomputable section
open Real Finset Babai.Alt Babai.Cube Vtlean.NonVN Classical
namespace Diameter250.Faster.Independent.WeightedStep
open RandomPrefix Exceptional WeightedBase

variable {n k p u : ℕ} {B : Finset (A n)} {μ : Babai.Law B}
  {b : Law (A n)} {m η a : ℝ}

/-- The number of exceptional ordered prefixes for a weighted source law. -/
theorem few_power (hn : 16 ≤ n) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (hk : 2 ≤ k) (kn : k+2 ≤ n) (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (low : a+4 ≤ 9*(k:ℝ))
    (price : 2*(a+5) ≤ ((k:ℝ)-1)*η) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-η)) :
    ((bad b μ u p).card : ℝ) ≤ 84 * (n:ℝ)^(3-a) * Fintype.card (Tuples n p) := by
  have np : 0 < n := by omega
  have range : Nest.Range n k p u (k-1) := ⟨hn, kn, hp, pu, by omega, by omega⟩
  have rate := NestedTest.rate_bound np hk ratio low (by rwa [mul_comm η])
  have comp := fun x y => (NestedTest.comparison (WeightedLetters.sample b)
    (fun c => (relative c).val) range mix x y).trans rate
  have haar := fun P (hP : P ∈ layer (Fin n) p) =>
    WeightedLower.lower b (by omega) matching bound moving P ((layer_mem.mp hP).le.trans pu.le)
  have base := exceptional_count np (show p ≤ n by omega) comp haar
  have eq : 42 * (n:ℝ)^3 * (2*(n:ℝ)^(-a)) = 84 * (n:ℝ)^(3-a) := by
    rw [sub_eq_add_neg, rpow_add (Nat.cast_pos.mpr np), rpow_ofNat]
    ring
  rw [eq] at base
  exact base

/-- Pass from any exceptional-prefix count to the gap estimate. -/
theorem of_count {D d e : ℝ} (hn : 0 < n) (half : 2*p ≤ n) (hD : 0 ≤ D)
    (count : ((bad b μ u p).card : ℝ) ≤ D * Fintype.card (Tuples n p))
    (hd : 0 ≤ d) (rows : Rows b μ u p d e) :
    min (1/448) ((1-4*D)*d) ≤ e := by
  apply GapChain.either_row hd hD
  rcases rows with h | ⟨E,hE,iE,W,σ,U,x,eig,ne,prev,ang⟩
  · exact Or.inl h
  right
  have r := RowGap.exceptional_step (bad b μ u p) W.mass_nonneg W.sum_mass
    eig ne hd prev (fun z hz nz => BallRows.defect hn
      (by rw [underlying_card]; exact half)
      (fun fail => hz (mem_filter.mpr ⟨mem_univ _,fail⟩)) (ang z nz)) count
  rwa [sub_sub_cancel] at r

/-- The cost is summable over all levels below n when a > 4. -/
theorem step_power (hn : 16 ≤ n) (third : 3*u ≤ n)
    (matching : (n:ℝ)^u * m ≤ 1/6) (bound : ∀ g, b.mass g ≤ m)
    (moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card : ℝ))
    (hk : 2 ≤ k) (kn : k+2 ≤ n) (mix : μ.Mixes (Tuples n k) (precision n k))
    (hp : 0 < p) (pu : p < u) (low : a+4 ≤ 9*(k:ℝ))
    (price : 2*(a+5) ≤ ((k:ℝ)-1)*η) (ratio : (p:ℝ)/u ≤ (n:ℝ)^(-η))
    {d e : ℝ} (hd : 0 ≤ d) (rows : Rows b μ u p d e) :
    min (1/448) ((1-4*(84 * (n:ℝ)^(3-a)))*d) ≤ e :=
  of_count (by omega) (by omega) (by positivity)
    (few_power hn third matching bound moving hk kn mix hp pu low price ratio) hd rows

end Diameter250.Faster.Independent.WeightedStep
end
