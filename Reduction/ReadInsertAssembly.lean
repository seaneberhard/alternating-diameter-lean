import Reduction.ReadPlainStart
import Reduction.ReadMiddle
import Reduction.ReadFullVolume
import Reduction.ReadFullPieces
import Reduction.ReadInsertStep

/-! Iteration of the insertion step with the single permutation from
Proposition 8.1. Both branches use radius 2,000,000 r. The low-growth
branch only needs the displayed bound for images of lists. -/
noncomputable section
open Real Finset Vtlean.NonVN Vtlean.FiniteSimple
namespace Babai.Alt.Reading.Insert
open Direct Overlap Endgame Opening Decoder

private def gain : ℝ := 1 + 1/10^14

private def stopping {n : ℕ} (S : Finset (A n)) (x : ℝ × ℕ) : Prop :=
  (n:ℝ)^(1/1000000:ℝ) ≤ volume S x.1 ∨ ¬ Separated S (2000000*x.1)

/-- Either retain the level under volume growth or pay for the rounded
increase from the small difference E(36r) - E(r). -/
private theorem progress {n k : ℕ} {S : Finset (A n)} {r : ℝ}
    (hk : 100 ≤ k) (hr : 0 ≤ r) (lev : Level S r k)
    (grow : 10^14*(volume S (36*r)-volume S r) ≤ volume S r →
      Level S (2000000*r) (51*k/50)) :
    ∃ j ≥ k, Level S (2000000*r) j ∧
      gain*((k:ℝ)*volume S r) ≤ j*volume S (2000000*r) := by
  have up : r ≤ 2000000*r := by linarith
  by_cases high : gain * volume S r < volume S (2000000*r)
  · refine ⟨k,le_rfl,lev.radius up,?_⟩
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left high.le (Nat.cast_nonneg k)
  have small : 10^14*(volume S (36*r)-volume S r) ≤ volume S r := by
    have h36 : volume S (36*r) ≤ volume S (2000000*r) := volume_le (ball_mono (by linarith))
    unfold gain at high
    linarith only [le_of_not_gt high,h36]
  refine ⟨51*k/50,by omega,grow small,?_⟩
  have a : gain ≤ 101/100 := by norm_num [gain]
  have b : (101:ℝ)*k ≤ 100*(↑(51*k/50 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 101*k ≤ 100*(51*k/50))
  rw [← mul_assoc]
  refine mul_le_mul ?_ (volume_le (ball_mono up)) (volume_nonneg _ _) (by positivity)
  exact (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg k)).trans (by linarith only [b])

private theorem climb {n : ℕ} {S : Finset (A n)} {R : ℝ}
    (hn : Large n) (hr : 1 ≤ R) (level : Level S R (start n))
    (run : ∀ {k : ℕ} {r : ℝ}, R ≤ r → start n ≤ k →
      (k:ℝ) ≤ (n:ℝ)^(1/1000000:ℝ) → Level S r k → Separated S (36*r) →
      10^14*(volume S (36*r)-volume S r) ≤ volume S r →
      Level S (2000000*r) (51*k/50)) :
    ∃ s ≥ R, ((n:ℝ)^(1/1000000:ℝ) ≤ volume S s ∨ ¬ Separated S (2000000*s)) ∧
      s ≤ (n:ℝ)^(Babai.Radius.cost gain 2000000)*R := by
  have hr0 (x : ℝ × ℕ) (hx : state S R x) : 0 ≤ x.1 := (zero_le_one.trans hr).trans hx.1
  have kp : 1 ≤ (start n:ℝ) := Nat.one_le_cast.mpr (by have := hn.start_low; omega)
  have advance (x : ℝ × ℕ) (hx : state S R x) :
      stopping S x ∨ (score S x < (n:ℝ)^3 ∧
        ∃ y, state S R y ∧ y.1 ≤ 2000000*x.1 ∧ gain * score S x ≤ score S y) := by
    obtain ⟨r,k⟩ := x
    have r0 : 0 ≤ r := hr0 _ hx
    obtain ⟨hrR,hk,lev⟩ := hx
    change R ≤ r at hrR
    change start n ≤ k at hk
    change Level S r k at lev
    by_cases high : (n:ℝ)^(1/1000000:ℝ) ≤ volume S r
    · exact Or.inl (Or.inl high)
    by_cases sep : Separated S (2000000*r)
    case neg => exact Or.inl (Or.inr sep)
    have low := lt_of_not_ge high
    have small := lev.size.trans_lt low
    obtain ⟨j,which,next,inc⟩ := progress (by have := hn.start_low; omega) r0 lev
      (run hrR hk small.le lev (sep.mono (by linarith)))
    have up : r ≤ 2000000*r := by linarith
    have sn := Real.rpow_le_self_of_one_le hn.one.le (show (1/1000000:ℝ) ≤ 1 by norm_num)
    have limit := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (small.trans_le sn).le (low.trans_le sn) (volume_nonneg S r) hn.pos
    exact Or.inr ⟨limit.trans_le (by rw [← sq]; exact pow_le_pow_right₀ hn.one.le (by decide)),
      (2000000*r,j),⟨hrR.trans up,show start n ≤ j by omega,next⟩,le_rfl,inc⟩
  obtain ⟨⟨s,k⟩,hs,stop,cost⟩ := reach (P:=score S) (r:=Prod.fst)
    (by norm_num : (1:ℝ) ≤ 2000000) (by norm_num [gain] : 1 < gain) hn.pos
    (by linarith [hn.L] : 1 ≤ log (n:ℝ)) hr0 (stopping S) advance
    (R,start n) ⟨le_rfl,le_rfl,level⟩ (one_le_mul_of_one_le_of_one_le kp (kp.trans level.size))
  exact ⟨s,hs.1,stop,cost⟩

private theorem stop_volume {n : ℕ} {S : Finset (A n)} {r : ℝ}
    (hn : Large n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ r) (lev : Level S r (start n))
    (stop : (n:ℝ)^(1/1000000:ℝ) ≤ volume S r ∨ ¬ Separated S (2000000*r)) :
    (n:ℝ)^(1/1000000:ℝ) ≤ volume S ((n:ℝ)^41*r) := by
  have hr0 := zero_le_one.trans hr
  have cap : 2000000 ≤ (n:ℝ) := by linarith [hn.log,Real.log_le_sub_one_of_pos hn.pos]
  have up : r ≤ 2000000*r := by linarith
  have last : (n:ℝ)^40*(2000000*r) ≤ (n:ℝ)^41*r := by
    rw [pow_succ (n:ℝ) 40, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap hr0) (by positivity)
  rcases stop with high|bad
  · exact high.trans (volume_le (ball_mono (le_mul_of_one_le_left hr0 (one_le_pow₀ hn.one.le))))
  rcases Reading.fixed_volume hn gen (hr.trans up) (lev.radius up) bad with full|many
  · exact full_volume hn gen (by norm_num) (full.trans last)
  refine (rpow_le_rpow_of_exponent_le hn.one.le
    (by norm_num : (1/1000000:ℝ) ≤ 1/1000)).trans (many.trans (volume_le (ball_mono ?_)))
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn.one.le (by decide : 30 ≤ 40))
    (by linarith : 0 ≤ 2000000*r)) last

private theorem close (step : Step) :
    ∃ (a : ℝ) (N : ℕ), ∀ n ≥ N, ∀ S : Finset (A n),
      Subgroup.closure (S : Set (A n)) = ⊤ →
        ∀ R ≥ (1:ℝ), Level S R (start n) → diam S ≤ (n:ℝ)^a*R := by
  let K : ℕ := 10^12
  obtain ⟨b,M,finish⟩ := Redraft.volume_exit (1/1000000) (by norm_num)
  obtain ⟨J,ready⟩ := eventually_large
  refine ⟨b+(41+(Babai.Radius.cost gain 2000000 + ((K+10:ℕ):ℝ))),max J M,?_⟩
  intro n large S gen R hr level
  obtain ⟨j,q⟩ := max_le_iff.mp large
  have hn := ready n j
  have hn' : 1 < n := by have := hn.size; omega
  have hL : 8*((K:ℝ)+10) ≤ log (n:ℝ) := by
    apply le_trans _ hn.log
    norm_num [K]
  have init : R ≤ (n:ℝ)^(K+10)*R :=
    le_mul_of_one_le_left (zero_le_one.trans hr) (one_le_pow₀ hn.one.le)
  obtain ⟨g,pow,later⟩ := FullPieces.prop8_1 (K:=K) le_rfl (by omega : 0 < n)
    hL (zero_le_one.trans hr) level
  obtain ⟨s,hs,stop,cost⟩ := climb hn (hr.trans init) (level.radius init)
    (fun {k r} hrs hk small lev sep =>
      step hn' hn.log ((zero_le_one.trans hr).trans (init.trans hrs)) hk small lev sep
        (pow.mono hrs) (fun _ T d => (later r hrs sep).2.1 T d))
  have up := init.trans hs
  have bound := stop_volume hn gen (hr.trans up) (level.radius up) stop
  have ht : s ≤ (n:ℝ)^41*s := le_mul_of_one_le_left
    (zero_le_one.trans (hr.trans up)) (one_le_pow₀ hn.one.le)
  rw [rpow_add hn.pos,mul_assoc]
  refine (finish n q S gen _ (hr.trans (up.trans ht)) (level.radius (up.trans ht)) bound).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [rpow_add hn.pos,rpow_add hn.pos,rpow_natCast,show (n:ℝ)^(41:ℝ) = (n:ℝ)^41 by norm_cast]
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left cost (by positivity)

theorem alternating_of_step (step : Step) :
    ∃ C : ℕ, ∀ n ≥ 5, ∀ S : Finset (A n),
      Subgroup.closure (S : Set (A n)) = ⊤ →
        (SimpleGraph.mulCayley (S : Set (A n))).diam ≤ n^C := by
  obtain ⟨d,b,N,hd,hb,startLaw⟩ := Plain.opening Plain.opening_from_growth (by norm_num : (0:ℝ) < 1/10^8)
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


/-- One exponent in both parity classes. -/
theorem short_words_of_step (step : Step) :
    ∃ C : ℕ, ∀ n ≥ 5,
      (∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
        (SimpleGraph.mulCayley (S : Set (A n))).diam ≤ n^C) ∧
      (∀ T : Finset (Equiv.Perm (Fin n)), Subgroup.closure (T : Set (Equiv.Perm (Fin n))) = ⊤ →
        (SimpleGraph.mulCayley (T : Set (Equiv.Perm (Fin n)))).diam ≤ 3*n^C+1) := by
  obtain ⟨C,alt⟩ := alternating_of_step step
  exact ⟨C, fun n hn => ⟨alt n hn, symmetric_bound hn (alt n hn)⟩⟩


/-- One polynomial exponent for the alternating and symmetric groups,
using the insertion argument of Sections 9–11 at every separated step. -/
theorem short_words_redraft :
    ∃ C : ℕ, ∀ n ≥ 5,
      (∀ S : Finset (A n), Subgroup.closure (S : Set (A n)) = ⊤ →
        (SimpleGraph.mulCayley (S : Set (A n))).diam ≤ n^C) ∧
      (∀ T : Finset (Equiv.Perm (Fin n)), Subgroup.closure (T : Set (Equiv.Perm (Fin n))) = ⊤ →
        (SimpleGraph.mulCayley (T : Set (Equiv.Perm (Fin n)))).diam ≤ 3*n^C+1) :=
  short_words_of_step prop11_3

#print axioms short_words_redraft
end Babai.Alt.Reading.Insert
end
