import Six.RouteSetup

/-! Selection at every level of one common pair of short conjugators.
Paper.tex lines 1877–1893, 2380–2391 and 2664–2673. -/
noncomputable section
namespace Six.RouteSelection
open Real Finset Babai.Alt Diameter250 RouteSetup RouteLate RoutePick RouteLeaf

variable {n k : ℕ}

private lemma failure_nonneg {I : Type} [Fintype I] (v : Walk I n) (a : Fin n) :
    0 ≤ v.failure a := by
  unfold Walk.failure
  apply sum_nonneg
  intro i _
  split
  · exact le_rfl
  · exact v.p.nn i

theorem choose (hn : Room n) {m h : ℕ} {w : A n} {P : _root_.Law (A n)}
    {z : OnAlt.Vector n k} {Y : ℝ} (hy : 0 < Y)
    (ht : (2:ℝ)^h ≤ 2*(n:ℝ)^(0.0748:ℝ)) (he : OnAlt.Energy z P ≤ Y^2)
    (est : RouteSetup.Estimates w P m h) :
    ∃ σ τ : A n, P.mass σ ≠ 0 ∧ P.mass τ ≠ 0 ∧
      TraceFinal.D z σ ≤ 4*Y ∧ TraceFinal.D z τ ≤ 4*Y ∧
      RouteSetup.Selected (RouteSetup.conj w σ) (RouteSetup.conj w τ) m h := by
  have hp := hn.pos
  have hl : (h:ℝ) ≤ log (n:ℝ) := by
    have hlog := log_le_log (by positivity) ht
    rw [log_pow, log_mul (by norm_num) (by positivity), log_rpow hp] at hlog
    linarith only [hlog, hn.L, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_left Vtlean.NonVN.half_le_log_two (Nat.cast_nonneg (α:=ℝ) h)]
  have hd : 0 < (n:ℝ)^(-0.016:ℝ) := rpow_pos_of_pos hp _
  have hg : 0 < (n:ℝ) * (eta n)^2 := mul_pos hp (pow_pos (rpow_pos_of_pos hp _) _)
  have h1 := small_div (n := n) (h := h) (p := RouteConj.law P)
    (a := across w oneHS) hd (fun i hi => ⟨fun _ => by
      unfold across oneHS
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _, est.one i hi⟩)
  have h2 := small_div (n := n) (h := h) (p := RouteConj.law P)
    (a := across w twoHS) hd (fun i hi => ⟨fun _ => by
      unfold across twoHS
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _, est.two i hi⟩)
  have h3 := small_div (n := n) (h := h) (p := RouteConj.law P)
    (a := across w loss) hg (fun i hi => ⟨fun _ => by
      unfold across loss
      exact sum_nonneg fun a _ => failure_nonneg _ a, est.avg i hi⟩)
  have h4 : Small n h (RouteConj.law P) (across w (scant m h)) := by
    intro i hi
    constructor
    · intro j
      unfold across scant
      split <;> norm_num
    · rcases hi.eq_or_lt with rfl | hlt
      · simp only [across, scant, lt_self_iff_false, false_and, ite_false, RouteLaw.Law.const]
        positivity
      · exact est.supply i hlt
  obtain ⟨j,hj,hc,good⟩ := pick hn hl (RouteConj.law P) _ _ _ _ (RouteConj.cost z Y)
    (RouteConj.nonneg z Y) (RouteConj.mean z P hy he) h1 h2 h3 h4
  obtain ⟨s,t⟩ := RouteConj.supported P j hj
  obtain ⟨ds,dt⟩ := RouteConj.short z hy j hc
  refine ⟨j.1,j.2,s,t,ds,dt,?_,?_,?_,?_⟩
  · exact fun i hi => (div_le_one hd).mp (good i hi).1
  · exact fun i hi => (div_le_one hd).mp (good i hi).2.1
  · exact fun i hi => (div_le_one hg).mp (good i hi).2.2.1
  · intro i hi
    by_contra! bad
    have ha := (good i hi.le).2.2.2
    unfold across scant at ha
    rw [ite_eq_left ⟨hi,bad⟩] at ha
    norm_num at ha

end Six.RouteSelection
