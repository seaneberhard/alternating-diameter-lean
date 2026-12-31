import Ten.VolumeTrace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Ten.InitialTrace

/-!
# Uniform allowances for logarithmic factors and rounding
-/

open Real Filter Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n d t : ℕ} {x y Y ε : ℝ}
theorem largePower (he : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ)^ε :=
  ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop C)

theorem shiftPower (h : x < y) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^x ≤ (n:ℝ)^y := by
  filter_upwards [largePower (sub_pos.mpr h) C,eventually_ge_atTop 1] with n e hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (mul_le_mul_of_nonneg_right e (rpow_nonneg np.le x)).trans_eq
  rw [← rpow_add np,sub_add_cancel]

theorem polylog (he : 0 < ε) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(log (n:ℝ))^k ≤ (n:ℝ)^ε := by
  let z := ε/((k:ℝ)+1)
  have pos : 0 < z := by unfold z; positivity
  have q := (isLittleO_log_rpow_atTop pos).bound zero_lt_one
  filter_upwards [largePower pos C,tendsto_natCast_atTop_atTop.eventually q,
    eventually_ge_atTop 1] with n big cost hn
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le np
  simp only [norm_eq_abs,one_mul,abs_of_nonneg (rpow_nonneg pn.le z),
    abs_of_nonneg (log_nonneg np)] at cost
  refine (mul_le_mul big (pow_le_pow_left₀ (log_nonneg np) cost k)
    (pow_nonneg (log_nonneg np) _) (rpow_nonneg pn.le _)).trans_eq ?_
  rw [← rpow_mul_natCast pn.le,← rpow_add pn]
  congr 1
  unfold z
  field_simp
  exact add_comm _ _

theorem initialLevel (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, (1000 * log (n:ℝ))^2 ≤ (n:ℝ)^x := by
  filter_upwards [polylog hx (1000^2) 2] with n h
  rwa [mul_pow]

end Ten.Reload
end

/-!
## Rounded lengths below the square-root threshold
-/

open Real Filter Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n d t : ℕ} {x y Y ε : ℝ}
theorem rounded (top : Y < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ {y : ℝ}, 0 ≤ y → y ≤ Y →
      ∃ d : ℕ, (n:ℝ)^y ≤ d ∧ (d:ℝ) ≤ 2*(n:ℝ)^y ∧ 1000*d ≤ n ∧ 2*d^2 ≤ n := by
  filter_upwards [shiftPower (show Y < 1 by linarith) 2000,
    shiftPower (show Y*(↑(2:ℕ):ℝ) < 1 by norm_num; linarith) 8,eventually_ge_atTop 1]
    with n sml few hn
  intro y lo hi
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le np
  have lt := Nat.ceil_lt_add_one (rpow_nonneg pn.le y)
  have le : (⌈(n:ℝ)^y⌉₊:ℝ) ≤ 2*(n:ℝ)^y := by linarith only [lt,one_le_rpow np lo]
  have u := le.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le np hi) (by norm_num : (0:ℝ) ≤ 2))
  rw [rpow_one] at sml
  rw [rpow_mul_natCast pn.le,rpow_one] at few
  refine ⟨_,Nat.le_ceil _,le,?_,?_⟩
  · have h : 1000*(⌈(n:ℝ)^y⌉₊:ℝ) ≤ n := by linarith only [sml,u]
    exact_mod_cast h
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) u 2
  have h : 2*(⌈(n:ℝ)^y⌉₊:ℝ)^2 ≤ n := by linarith only [sq,few]
  exact_mod_cast h

end Ten.Reload
end

/-!
## Uniform estimate for the cost of the finite step
-/

open Real Filter Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n d t : ℕ} {x y Y ε : ℝ}
theorem uniformOverhead (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {x y : ℝ} {t d : ℕ}, (n:ℝ)^x ≤ t →
      (d:ℝ) ≤ 2*(n:ℝ)^y → overhead n t d ≤ (n:ℝ)^(y-x+ε) := by
  filter_upwards [polylog he (2*10^13) 5,eventually_ge_atTop 1] with n lg hn
  intro x y t d a b
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn := zero_lt_one.trans_le np
  have h := log_nonneg np
  unfold overhead
  rw [div_le_iff₀ ((rpow_pos_of_pos pn x).trans_le a)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a (rpow_nonneg pn.le _))
  rw [← rpow_add pn,show y-x+ε+x = ε+y by ring,rpow_add pn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right lg (rpow_nonneg pn.le y))
  linarith only [mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ 10^13*(log n)^5 by positivity)]

theorem roundVolume {K : ℕ} (nn : 1 ≤ (n:ℝ)) (cap : (d:ℝ) ≤ 2*(n:ℝ)^y)
    (vol : (n:ℝ)^(6*(n:ℝ)^y) ≤ K) : (n:ℝ)^(3*d) ≤ K := by
  rw [← rpow_natCast,Nat.cast_mul]
  refine (rpow_le_rpow_of_exponent_le nn ?_).trans vol
  norm_num
  linarith

end Ten.Reload
end

/-!
## A uniform advance in tuple height

The starting level may be polylogarithmic. Reaching a target does
not require rounding the initial height to a positive constant.
-/

open Real Filter Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n d t : ℕ} {x y Y ε : ℝ}
universe u
theorem fastVolume (top : Y < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Acting L E) (ξ : E)
      {x y W R : ℝ} {t : ℕ}, x ≤ y → 0 ≤ y → y ≤ Y →
      (1000*log (n:ℝ))^2 ≤ t → (n:ℝ)^x ≤ t → t ≤ n →
      AtTrace ρ ξ t W → R^2 ≤ W →
      ∀ V : Finset L, (∀ g ∈ V, (ρ.gauge ξ).dist g ≤ R) →
      (n:ℝ)^(6*(n:ℝ)^y) ≤ V.card →
      SmallAt (ρ.gauge ξ) (2*R) ∨ Reached ρ ξ y (W*(n:ℝ)^(y-x+ε)) := by
  filter_upwards [rounded top,uniformOverhead he,eventually_ge_atTop 4] with n fit cost hn
  intro L E _ _ ρ ξ x y W R t up lo hi base start tn saved radius V close vol
  have ok := (sq_nonneg R).trans radius
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  by_cases done : (n:ℝ)^y ≤ t
  · have big := one_le_rpow np (show 0 ≤ y-x+ε by linarith)
    exact .inr ⟨_,done,tn,saved.weaken (le_mul_of_one_le_right ok big)⟩
  obtain ⟨d,len,cap,sml,few⟩ := fit lo hi
  have td := Nat.cast_le.mp ((lt_of_not_ge done).le.trans len)
  refine (fromVolume ρ ξ hn base td sml few saved radius V close
    (roundVolume np cap vol)).imp_right fun h => ⟨d,len,by omega,h.weaken ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (cost start cap) ok

end Ten.Reload
end

/-!
## Keeping the short-support alternative through subsequent estimates

The parameter W bounds the mean square of the displacement.
For the exceptional outcome the displacement is at most √W.
-/

open Real Filter Equiv Finset Ten.Interval
open scoped Classical
noncomputable section
namespace Ten.Reload

variable {n d t : ℕ} {x y Y ε : ℝ}
universe u
variable {L : Subgroup (Perm (Fin n))} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Acting L E) (ξ : E) {W W' R : ℝ}
def Advance (y W : ℝ) : Prop :=
  SmallAt (ρ.gauge ξ) (√W) ∨ Reached ρ ξ y W

variable {ρ ξ}

theorem SmallAt.raise {D : Law.Gauge L} {r s : ℝ} (h : SmallAt D r)
    (le : r ≤ s) : SmallAt D s := by
  obtain ⟨g,ne,radius,fix⟩ := h
  exact ⟨g,ne,radius.trans le,fix⟩

theorem Advance.weaken (h : Advance ρ ξ y W) (price : W ≤ W') :
    Advance ρ ξ y W' :=
  h.imp (fun small => small.raise (sqrt_le_sqrt price)) (fun hit => hit.weaken price)

theorem lowerReached (hn : 1 ≤ (n:ℝ)) (xy : x ≤ y) (h : Reached ρ ξ y W) :
    Reached ρ ξ x W := by
  obtain ⟨t,lo,tn,tr⟩ := h
  exact ⟨t,(rpow_le_rpow_of_exponent_le hn xy).trans lo,tn,tr⟩

theorem Advance.shorten (h : Advance ρ ξ y W) (hn : 1 ≤ (n:ℝ)) (xy : x ≤ y) :
    Advance ρ ξ x W := h.imp_right (lowerReached hn xy)

theorem advanceVolume (top : Y < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : Subgroup (Perm (Fin n))} {E : Type u}
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Acting L E) (ξ : E)
      {x y W R : ℝ} {t : ℕ}, x ≤ y → 0 ≤ y → y ≤ Y →
      (1000*log (n:ℝ))^2 ≤ t → (n:ℝ)^x ≤ t → t ≤ n →
      AtTrace ρ ξ t W → R^2 ≤ W →
      ∀ V : Finset L, (∀ g ∈ V, (ρ.gauge ξ).dist g ≤ R) →
      (n:ℝ)^(6*(n:ℝ)^y) ≤ V.card → Advance ρ ξ y (W*(n:ℝ)^(y-x+ε)) := by
  filter_upwards [fastVolume.{u} top he,largePower he 4,eventually_ge_atTop 1] with n go c hn
  intro L E _ _ a ζ x y W R t up lo hi base start tn saved radius V close vol
  apply (go a ζ up lo hi base start tn saved radius V close vol).imp_left
  intro small
  apply small.raise
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have le := c.trans (rpow_le_rpow_of_exponent_le np (show ε ≤ y-x+ε by linarith))
  refine le_trans (le_abs_self _) ?_
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  rw [mul_pow,mul_comm]
  exact mul_le_mul radius (by norm_num; exact le) (sq_nonneg _) ((sq_nonneg R).trans radius)

end Ten.Reload
end

#print axioms Ten.Reload.largePower
#print axioms Ten.Reload.shiftPower
#print axioms Ten.Reload.polylog
#print axioms Ten.Reload.initialLevel
#print axioms Ten.Reload.rounded
#print axioms Ten.Reload.uniformOverhead
#print axioms Ten.Reload.roundVolume
#print axioms Ten.Reload.fastVolume
#print axioms Ten.Reload.SmallAt.raise
#print axioms Ten.Reload.Advance.weaken
#print axioms Ten.Reload.lowerReached
#print axioms Ten.Reload.Advance.shorten
#print axioms Ten.Reload.advanceVolume
