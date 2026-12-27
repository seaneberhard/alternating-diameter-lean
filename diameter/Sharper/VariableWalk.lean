import LargeBall
import VariableRows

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
