import Reduction.DirectBase
import Reduction.EndFinish
import Reduction.StartBridge
import Radius.Endpoint

/-! The direct fractional step suffices for the diameter bound. -/
open Real Finset Vtlean.NonVN Vtlean.FiniteSimple
noncomputable section
namespace Babai.Alt.Direct
open Overlap Endgame

def Step : Prop :=
  ∃ (C D δ : ℝ) (n₀ : ℕ), 1 < C ∧ 0 < D ∧ 0 < δ ∧
    ∀ {n k : ℕ} {S : Finset (A n)} {r : ℝ} {g : A n},
      n₀ ≤ n → 0 ≤ r → start n ≤ k → (k:ℝ) ≤ (n:ℝ)^δ →
      ListData S r g → Level S r k → Separated S (36*r) →
      D * Agreement.expense S r k ≤ volume S r → Level S (C*r) (51*k/50)

/-- Once k ≥ 100, rounding the new level down still gains a factor of 1.01.
Enlarging the cost parameter keeps the same ratio available on both branches. -/
private theorem progress {n k : ℕ} {S : Finset (A n)} {r C D : ℝ}
    (hk : 100 ≤ k) (hd : 0 < D) (hc : 1 ≤ C) (hr : 0 ≤ r) (lev : Level S r k)
    (gain : Agreement.expense S r k ≤ 6*(volume S (36*r)-volume S r))
    (grow : D * Agreement.expense S r k ≤ volume S r → Level S (C*r) (51*k/50)) :
    ∃ j ≥ k, Level S (max 36 C*r) j ∧
      ratio (max 100 D)*((k:ℝ)*volume S r) ≤ j*volume S (max 36 C*r) := by
  have up : r ≤ max 36 C*r := le_mul_of_one_le_left hr (hc.trans (le_max_right _ _))
  have cap : (100:ℝ) ≤ max 100 D := le_max_left _ _
  by_cases pay : D * Agreement.expense S r k ≤ volume S r
  · refine ⟨51*k/50,by omega,(grow pay).radius
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr),?_⟩
    have a : ratio (max 100 D) ≤ 101/100 := by
      unfold ratio
      have t : 1 / (6*max 100 D+1) ≤ 1/100 :=
        (div_le_iff₀ (by linarith : 0 < 6*max 100 D+1)).mpr (by linarith)
      linarith
    have b : (101:ℝ)*k ≤ 100*(↑(51*k/50 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 101*k ≤ 100*(51*k/50))
    rw [← mul_assoc]
    refine mul_le_mul ?_ (volume_le (ball_mono up)) (volume_nonneg _ _) (by positivity)
    exact (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg k)).trans (by linarith only [b])
  refine ⟨k,le_rfl,lev.radius up,?_⟩
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  refine le_trans ?_ (volume_le (ball_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)))
  have inc : 0 ≤ volume S (36*r)-volume S r :=
    sub_nonneg.mpr (volume_le (ball_mono (by linarith)))
  rw [ratio,add_mul,one_mul,div_mul_eq_mul_div,one_mul,← le_sub_iff_add_le']
  apply (div_le_iff₀ (by linarith : 0 < 6*max 100 D+1)).mpr
  linarith only [inc,lt_of_not_ge pay,mul_le_mul_of_nonneg_left gain hd.le,
    mul_le_mul_of_nonneg_right (le_max_right 100 D) inc]

/-- Use separation only while the iteration is running. -/
private theorem climb {n : ℕ} {S : Finset (A n)} {g : A n} {R C D δ : ℝ}
    (hn : Large n) (hr : 1 ≤ R) (level : Level S R (start n))
    (hc : 1 ≤ C) (hd : 0 < D) (hb : δ ≤ 1/4)
    (c : ∀ r ≥ R, Separated S (36*r) → ListData S r g)
    (db : ∀ {k : ℕ} {r : ℝ}, 0 ≤ r → start n ≤ k → (k:ℝ) ≤ (n:ℝ)^δ →
      ListData S r g → Level S r k → Separated S (36*r) →
      D * Agreement.expense S r k ≤ volume S r → Level S (C*r) (51*k/50)) :
    ∃ s ≥ R, ((n:ℝ)^δ ≤ volume S s ∨ ¬ Separated S (36*s)) ∧
      s ≤ (n:ℝ)^(Babai.Radius.cost (ratio (max 100 D)) (max 36 C))*R := by
  have hr0 (x : ℝ × ℕ) (hx : state S R x) : 0 ≤ x.1 := (zero_le_one.trans hr).trans hx.1
  have kp : 1 ≤ (start n:ℝ) := Nat.one_le_cast.mpr (by have := hn.start_low; omega)
  have advance (x : ℝ × ℕ) (hx : state S R x) :
      stopHere S δ x ∨ (score S x < (n:ℝ)^3 ∧
        ∃ y, state S R y ∧ y.1 ≤ max 36 C*x.1 ∧ ratio (max 100 D) * score S x ≤ score S y) := by
    obtain ⟨r,k⟩ := x
    have r0 : 0 ≤ r := hr0 _ hx
    obtain ⟨hrR,hk,lev⟩ := hx
    change R ≤ r at hrR
    change start n ≤ k at hk
    change Level S r k at lev
    by_cases high : (n:ℝ)^δ ≤ volume S r
    · exact Or.inl (Or.inl high)
    by_cases sep : Separated S (36*r)
    case neg => exact Or.inl (Or.inr sep)
    have low := lt_of_not_ge high
    have small := lev.size.trans_lt low
    have quarter := small.le.trans (rpow_le_rpow_of_exponent_le hn.one.le hb)
    have lists := c r hrR sep
    have bills := list_gain hn lists (by have := hn.start_low; omega) quarter lev
    obtain ⟨j,which,next,gain⟩ := progress (by have := hn.start_low; omega) hd hc r0 lev bills
      (db r0 hk small.le lists lev sep)
    have up : r ≤ max 36 C*r := le_mul_of_one_le_left r0 (hc.trans (le_max_right _ _))
    have sn := Real.rpow_le_self_of_one_le hn.one.le (show δ ≤ 1 by linarith)
    have limit := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (small.trans_le sn).le (low.trans_le sn) (volume_nonneg S r) hn.pos
    exact Or.inr ⟨limit.trans_le (by rw [← sq]; exact pow_le_pow_right₀ hn.one.le (by decide)),
      (max 36 C*r,j),⟨hrR.trans up,show start n ≤ j by omega,next⟩,le_rfl,gain⟩
  obtain ⟨⟨s,k⟩,hs,stop,cost⟩ := reach (P:=score S) (r:=Prod.fst)
    (hc.trans (le_max_right 36 C)) (ratio_bounds (hd.trans_le (le_max_right 100 D))).1 hn.pos
    (by linarith [hn.L] : 1 ≤ log (n:ℝ)) hr0 (stopHere S δ) advance
    (R,start n) ⟨le_rfl,le_rfl,level⟩ (one_le_mul_of_one_le_of_one_le kp (kp.trans level.size))
  exact ⟨s,hs.1,stop,cost⟩

private theorem close (step : Step) :
    ∃ (a : ℝ) (N : ℕ), ∀ n ≥ N, ∀ S : Finset (A n),
      Subgroup.closure (S : Set (A n)) = ⊤ →
        ∀ R ≥ (1:ℝ), Level S R (start n) → diam S ≤ (n:ℝ)^a*R := by
  obtain ⟨C,D,δ,N,hc,hd,hδ,run⟩ := step
  let K : ℕ := 10^12
  let ε := min δ (1/10000)
  have tiny : ε ≤ 1/10000 := min_le_right _ _
  have hb : ε ≤ 1/4 := by linarith
  obtain ⟨M,finish⟩ := volume_exit ε (lt_min hδ (by norm_num)) hb
  obtain ⟨J,ready⟩ := eventually_large
  refine ⟨Finish.exponent (Finish.expense ε)+total K C (max 100 D),max J (max N M),?_⟩
  intro n large S gen R hr level
  obtain ⟨j,h⟩ := max_le_iff.mp large
  obtain ⟨p,q⟩ := max_le_iff.mp h
  have hn := ready n j
  have hL : 8*((K:ℝ)+10) ≤ log (n:ℝ) := by
    apply le_trans _ hn.log
    norm_num [K]
  have init : R ≤ (n:ℝ)^(K+10)*R :=
    le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ hn.one.le)
  obtain ⟨g,c⟩ := setup_lists (K:=K) le_rfl (by have := hn.size; omega : 0 < n)
    hL (zero_le_one.trans hr) level
  obtain ⟨s,hs,stop,cost⟩ := climb hn (hr.trans init) (level.radius init) hc.le hd hb c
    (fun r0 hk small => run p r0 hk (small.trans
      (rpow_le_rpow_of_exponent_le hn.one.le (min_le_left _ _))))
  have up := init.trans hs
  have bound := stopped hn gen (hr.trans up) (level.radius up) tiny stop
  have ht : s ≤ (n:ℝ)^41*s := le_mul_of_one_le_left
    (zero_le_one.trans (hr.trans up)) (one_le_pow₀ hn.one.le)
  rw [rpow_add hn.pos,mul_assoc]
  refine (finish n q S gen _ (hr.trans (up.trans ht)) (level.radius (up.trans ht)) bound).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold total
  rw [rpow_add hn.pos,rpow_add hn.pos,rpow_natCast,show (n:ℝ)^(41:ℝ) = (n:ℝ)^41 by norm_cast]
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left cost (by positivity)

theorem polynomial (step : Step) :
    ∃ C : ℕ, ∀ n ≥ 5, ∀ S : Finset (A n),
      Subgroup.closure (S : Set (A n)) = ⊤ →
        (SimpleGraph.mulCayley (S : Set (A n))).diam ≤ n^C := by
  obtain ⟨d,b,N,hd,hb,startLaw⟩ := Opening.prop7_13 (by norm_num : (0:ℝ) < 1/10^8)
  obtain ⟨a,M,finish⟩ := close step
  let C : ℕ := max (max N M) ⌈a+b⌉₊
  refine ⟨C,?_⟩
  intro n five S gen
  have ng : 1 < (n:ℝ) := Nat.one_lt_cast.mpr (by omega)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow]
  by_cases small : n ≤ C
  · exact (crude gen).trans (pow_le_pow_right₀ ng.le small)
  have large : max N M ≤ n := (le_max_left _ _).trans (le_of_not_ge small)
  obtain ⟨i,j⟩ := max_le_iff.mp large
  have law := startLaw n i S gen (by
    intro proper
    let := simple five
    have hna : ¬ IsMulCommutative (A n) := by
      intro h
      exact bot_ne_top ((alternatingGroup.center_eq_bot
        (α := Fin n) (by rw [Nat.card_fin]; omega)).symm.trans (Subgroup.center_eq_top_iff.mpr h))
    exact simple_growth hna gen (one_le_rpow ng.le (zero_le_one.trans hd)) proper.le)
  have up : 1 ≤ (n:ℝ)^b := one_le_rpow ng.le (zero_le_one.trans (hd.trans hb))
  refine (finish n j S gen _ up law).trans ?_
  rw [← rpow_add (zero_lt_one.trans ng),← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le ng.le
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))

end Babai.Alt.Direct
end
