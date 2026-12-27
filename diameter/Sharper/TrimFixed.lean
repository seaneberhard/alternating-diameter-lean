import TwoObstacles
import Faster.Fixed

/-!
Adapted from Thirteen/Shrink.lean. When the current fixed count exceeds
q^955, its squared count divided by n exceeds q^910. This leaves q^900
points at the first crossing and preserves every lower bound up to q^900.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai.Alt Babai.Alt.Blocks
namespace Diameter250.Faster.Independent.TrimFixed
open Classical Babai.Alt.Nest Babai.Alt.Paths
variable {n : ℕ} {S B : Finset (A n)} {r q b : ℝ} {g : A n}

private lemma fixed_square (t : Size n q) {μ : Babai.Law B} (u : Kernel μ univ q)
    {g : A n} (lo : q^955 ≤ ((fixed g).card:ℝ)) :
    ∃ v ∈ B, q^900 ≤ ((fixed (lowerWord g v)).card:ℝ) ∧
      (11/10*((fixed (lowerWord g v)).card:ℝ))*n ≤ (11/10*((fixed g).card:ℝ))^2 := by
  have h := t.pos
  have np := t.large.pos
  let f := ((fixed g).card:ℝ)
  let c := f*(f/n)
  have s : q^910 ≤ c := by
    unfold c
    refine le_trans ?_ (mul_le_mul lo (div_le_div_of_nonneg_right lo np.le)
      (by positivity) (by positivity))
    rw [← t.total]
    field_simp
    exact le_of_eq (by ring)
  have b := u.typical t (subset_univ (fixed g)) (subset_univ (fixed g))
  rw [card_univ,Fintype.card_fin] at b
  have d := b ((pow_le_pow_right₀ t.one (by decide : 14 ≤ 910)).trans s)
  have a : μ.prob (fun v => 100 ≤ ((Babai.Alt.Blocks.extra g v).card:ℝ)) ≤ 1/50 := by
    have e := (μ.markov (P:=fun v => 100 ≤ ((Babai.Alt.Blocks.extra g v).card:ℝ)) (r:=100)
      (f:=fun v => ((Babai.Alt.Blocks.extra g v).card:ℝ)) (fun _ _ => by positivity)
      (fun _ _ => id)).trans (Babai.Alt.Blocks.extra_bound t u g)
    linarith only [e]
  obtain ⟨v,hv,h1,h2⟩ := μ.avoid_two d a (by norm_num)
  refine ⟨v,hv,?_⟩
  rw [split_count,Nat.cast_add]
  have v1 := abs_lt.mp (lt_of_not_ge h1)
  have v2 := lt_of_not_ge h2
  constructor
  · linarith only [v1.1,s,t.step (by decide : 900 < 910),pow_pos h 900,
      Nat.cast_nonneg (α:=ℝ) (Babai.Alt.Blocks.extra g v).card]
  have upper : ((intersect (fixed g) (fixed g) v).card:ℝ) +
      (Babai.Alt.Blocks.extra g v).card ≤ 11/10*(f*(f/n)) := by
    linarith only [v1.2,v2,s,t.sliver (by decide : 0 < 910)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper
    (by norm_num : (0:ℝ) ≤ 11/10)) np.le).trans_eq ?_
  unfold f
  field_simp

private lemma double_credit {x y N : ℝ} {i : ℕ} (hn : 0 < N) (hx : 0 ≤ x)
    (credit : (6/5:ℝ)^i*(11/10*x) ≤ N) (step : (11/10*y)*N ≤ (11/10*x)^2) :
    (6/5:ℝ)^(i+i)*(11/10*y) ≤ N := by
  apply le_of_mul_le_mul_right _ hn
  calc
    _ = ((6/5:ℝ)^i)^2*((11/10*y)*N) := by rw [pow_add]; ring
    _ ≤ ((6/5:ℝ)^i)^2*(11/10*x)^2 := mul_le_mul_of_nonneg_left step (sq_nonneg _)
    _ = ((6/5:ℝ)^i*(11/10*x))^2 := (mul_pow _ _ _).symm
    _ ≤ N^2 := pow_le_pow_left₀ (by positivity) credit 2
    _ = N*N := sq N

private lemma square_cost {x : ℝ} {i : ℕ} (hx : 1 ≤ x)
    (credit : (6/5:ℝ)^i*(11/10*x) ≤ (n:ℝ)) : (i:ℝ)^2 ≤ (1000*log (n:ℝ))^2 := by
  have b : (6/5:ℝ)^i ≤ (n:ℝ) :=
    (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 11/10*x)).trans credit
  have l := Real.log_le_log (by positivity) b
  rw [Real.log_pow] at l
  have a : 1/6 ≤ log (6/5:ℝ) := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 6/5)]
  have bound : (i:ℝ) ≤ 1000*log (n:ℝ) := by
    linarith only [l,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) i)]
  exact pow_le_pow_left₀ (by positivity) bound 2

private lemma reduce_fixed (t : Size n q) (hr : 1 ≤ r)
    {μ : Babai.Law (ball S r)} (u : Kernel μ univ q)
    (g : A n) (i : ℕ) (hi : 1 ≤ i) (hg : g ∈ ball S ((i:ℝ)^2*r))
    (lo : q^900 ≤ ((fixed g).card:ℝ)) (cap : 4*((fixed g).card:ℝ) ≤ 3*n)
    (credit : (6/5:ℝ)^i*(11/10*((fixed g).card:ℝ)) ≤ (n:ℝ)) :
    ∃ h ∈ ball S ((1000*log (n:ℝ))^2*r),
      q^900 ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^955 := by
  have hp : 1 ≤ ((fixed g).card:ℝ) := (one_le_pow₀ t.one).trans lo
  have r0 := zero_le_one.trans hr
  by_cases done : ((fixed g).card:ℝ) ≤ q^955
  · exact ⟨g,ball_mono (mul_le_mul_of_nonneg_right (square_cost hp credit) r0) hg,lo,done⟩
  obtain ⟨v,hv,a,b⟩ := fixed_square t u (le_of_not_ge done)
  have drop : (fixed (lowerWord g v)).card < (fixed g).card := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply lt_of_mul_lt_mul_right _ t.large.pos.le
    linarith only [b,mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) (fixed g).card),
      mul_pos (zero_lt_one.trans_le hp) t.large.pos]
  have cap' : 4*((fixed (lowerWord g v)).card:ℝ) ≤ 3*n := by
    linarith only [cap,Nat.cast_lt (α:=ℝ) |>.mpr drop]
  have hs : r ≤ (i:ℝ)^2*r :=
    le_mul_of_one_le_left r0 (one_le_pow₀ (Nat.one_le_cast.mpr hi))
  have s0 := r0.trans hs
  have m : lowerWord g v ∈ ball S (((i+i:ℕ):ℝ)^2*r) := by
    apply ball_mono _ (mem_ball_mul s0 (by positivity) (mem_ball_inv hg) (back_length r0 s0 hv hg))
    rw [Nat.cast_add]
    linarith only [hs]
  exact reduce_fixed t hr u _ (i+i) (by omega) m a cap'
    (double_credit t.large.pos (Nat.cast_nonneg _) credit b)
termination_by (fixed g).card

theorem trim_at {j : ℕ} (hj : 2 ≤ j) (t : Size n q) (hr : 1 ≤ r) (level : Level S r j)
    (hg : g ∈ ball S r) (_ne : g ≠ 1) (cap : 4*((fixed g).card:ℝ) ≤ 3*n)
    (_hb : 0 ≤ b) (top : b ≤ q^900) (lo : b ≤ ((fixed g).card:ℝ)) :
    ∃ h ∈ ball S ((1000*log (n:ℝ))^2*r),
      b ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^955 := by
  by_cases done : ((fixed g).card:ℝ) ≤ q^955
  · have paid : 1 ≤ (1000*log (n:ℝ))^2 := one_le_pow₀ (by linarith only [t.large.L])
    exact ⟨g, ball_mono (le_mul_of_one_le_left (zero_le_one.trans hr) paid) hg, lo, done⟩
  have high : q^900 ≤ ((fixed g).card:ℝ) :=
    (pow_le_pow_right₀ t.one (by decide : 900 ≤ 955)).trans (le_of_not_ge done)
  obtain ⟨k, μ, h⟩ := level
  have credit : (6/5:ℝ)^1*(11/10*((fixed g).card:ℝ)) ≤ (n:ℝ) := by
    rw [pow_one]
    linarith only [cap,Nat.cast_nonneg (α:=ℝ) (fixed g).card]
  obtain ⟨w, hw, lower, upper⟩ := reduce_fixed t hr (t.exact_kernel h k (by omega))
    g 1 (by decide) (by simpa using hg) high cap credit
  exact ⟨w, hw, top.trans lower, upper⟩

theorem trim (t : Size n q) (hr : 1 ≤ r) (level : Level S r (start n))
    (hg : g ∈ ball S r) (_ne : g ≠ 1) (cap : 4*((fixed g).card:ℝ) ≤ 3*n)
    (_hb : 0 ≤ b) (top : b ≤ q^900) (lo : b ≤ ((fixed g).card:ℝ)) :
    ∃ h ∈ ball S ((1000*log (n:ℝ))^2*r),
      b ≤ ((fixed h).card:ℝ) ∧ ((fixed h).card:ℝ) ≤ q^955 := by
  exact trim_at (by have := t.large.start_low; omega) t hr level hg _ne cap _hb top lo


end Diameter250.Faster.Independent.TrimFixed
end
