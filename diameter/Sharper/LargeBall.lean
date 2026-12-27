import Opening
import SplitEigen
import IdentifyRow
import PrefixVariance
import OpenGap

/-! Section 4, instantiated on ordered tuples in the alternating group.
The only mathematical input besides the volume hypothesis and generation
in of_level is the fixed degree pointwise law. -/
noncomputable section
open Real Filter Finset Vtlean.NonVN Babai.Alt
namespace Diameter250.Faster.Independent.LargeBall
open BallSizes JointWords Opening IdentifyRow

variable {n p u : ℕ} {S B C : Finset (A n)} {r δ : ℝ}

theorem make_rows {μ : Babai.Law B} {W : Law (A n)} {w : Babai.Law C}
    (agree : ∀ f, W.ex f = w.mean f)
    (rev : ∀ f, W.ex (fun h => f h⁻¹) = W.ex f)
    (dom : ∀ h, (forward S μ).mass h ≤ 4 * W.mass h)
    (hp : p ≤ u) (hu : u < n) {d e : ℝ}
    (prev : Maximal w p d) (curr : Maximal w (p+1) e) :
    BallRows.Rows S μ u p d e := by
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
    obtain ⟨J,left,right,same,kernel⟩ := couple (S:=S) (P:=Exceptional.underlying z) μ
      (by rw [Exceptional.underlying_card]; exact hp) hu.le
    exact identify (T:=BallRows.trans S μ u) (x:=x) off center nz J _ W
      left right same kernel dom

theorem of_level : ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)} {r : ℝ},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    √(n:ℝ) * log (n:ℝ)^2 ≤ volume S (radius n) →
    0 ≤ r → radius n + r ≤ (n:ℝ)^(351/100:ℝ) →
    Level S r 8000 → diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_room,BallRows.finish (by norm_num : (0:ℝ) < 1/8)] with n hn done
  intro S r gen vol hr len level
  obtain ⟨_,μ,mix⟩ := level
  have bounds := BallSizes.large_ball hn vol
  have tn : t n < n := by
    have := bounds.fit
    have := bounds.third
    have := bounds.above
    omega
  have supp := (Opening.support (S:=S) (μ:=μ) hr).trans (ball_mono len)
  obtain ⟨W,w,v,same,rev,dom,wait,move⟩ := BuildWalk.build _ (by positivity) supp
  obtain ⟨gap,best⟩ := spectrum same rev
  obtain ⟨f,hf,ne,eig⟩ := (best 8000 (by decide) (bounds.above.trans tn)).2
  have first := PrefixVariance.eigen_bound
    (OpenGap.opening hn mix (forward_ex S μ) wait move) hf ne eig
  refine done (W:=w) (V:=v) (gap:=gap) gen vol mix first ?_
    (BuildWalk.waiting wait _) (BuildWalk.adjoint same rev _)
    (best _ (by have := bounds.above; omega) tn).1
  intro p hp pt _
  exact make_rows same rev dom (by have := bounds.fit; omega)
    (by have := bounds.third; omega) (best p (by omega) (pt.trans tn))
    (best (p+1) (by omega) (by omega))


/-- Any fixed positive gap at degree 8000 suffices. The base law can even
be asymmetric if one uses the displayed squared norm estimate. -/
theorem of_contraction (pos : 0 < δ) (one : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Finset (A n)},
    Subgroup.closure (S : Set (A n)) = ⊤ →
    √(n:ℝ) * log (n:ℝ)^2 ≤ volume S (radius n) →
    (NeedsMixing S → ∃ b : Babai.Law (ball S (radius n)),
      b.Damps (Tuples n 8000) ((1-δ)^2)) →
    diam S ≤ (n:ℝ)^5 := by
  filter_upwards [eventually_room,of_level,combine_five,eventually_log (88000/δ)] with n hn good small big
  intro S gen vol init
  by_cases move : NeedsMixing S
  · obtain ⟨b,hd⟩ := init move
    have hR : 0 ≤ radius n := by unfold radius; positivity
    have L : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
    have hl := hn.plus
    have level := EntryMix.level_of_damps (by have := hn.size; omega) hR pos one hd
    refine good gen vol (by positivity) ?_ level
    have a : 11*(↑(8000:ℕ):ℝ)*log (n:ℝ)/δ ≤ log (n:ℝ)^2 := by
      push_cast
      rw [div_le_iff₀ pos]
      linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp big) hl.le]
    have m := Nat.ceil_lt_add_one (by positivity :
      0 ≤ 11*(↑(8000:ℕ):ℝ)*log (n:ℝ)/δ)
    have f : 1 + (⌈11*(↑(8000:ℕ):ℝ)*log (n:ℝ)/δ⌉₊:ℝ) ≤ log (n:ℝ)^10 := by
      have y : 3 ≤ log (n:ℝ)^8 :=
        (show 3 ≤ log (n:ℝ) by linarith only [hn.L]).trans (le_self_pow₀ L (by decide))
      linarith only [m,a,mul_le_mul_of_nonneg_right y (sq_nonneg (log (n:ℝ))),one_le_pow₀ L (n:=2)]
    rw [← one_add_mul]
    exact (mul_le_mul_of_nonneg_right f hR).trans
      (hn.power (by norm_num : (7:ℝ)/2 + 1/10^12 ≤ 351/100))
  · exact small gen (fun h => (move h).elim)

end Diameter250.Faster.Independent.LargeBall
end
