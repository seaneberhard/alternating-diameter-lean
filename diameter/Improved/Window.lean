import Improved.Standard
import Improved.FixedCost
import Improved.Buffered
import Sharp

/-!
# Two exits, the shorter window and the intermediate potential

Two different constants control the minimum volume and the radius
increase. Both use the projection argument for the suffix.
-/
noncomputable section
open Real Filter Vtlean.NonVN Babai.Alt Babai.Sharp
namespace Diameter250
variable {n K : ℕ} {S : Finset (A n)} {q r R : ℝ}

def beta : ℝ := Split.reachExponent
def aVol : ℝ := 7999/10^10
def aFix : ℝ := 9/10000

def plan (q : ℝ) : Parameters :=
  { rates with δ := beta, finish := q, d0 := by norm_num [beta,Split.reachExponent], d1 := by norm_num [beta,Split.reachExponent] }

structure Exits (n : ℕ) (q : ℝ) : Prop where
  high : ∀ {S : Finset (A n)} {r : ℝ}, Subgroup.closure (S : Set (A n)) = ⊤ →
    1 ≤ r → Level S r (start n) → (n:ℝ)^beta ≤ volume S r → diam S ≤ (n:ℝ)^q*r
  sep : ∀ {S : Finset (A n)} {r : ℝ}, Subgroup.closure (S : Set (A n)) = ⊤ →
    1 ≤ r → Level S r (start n) → (n:ℝ)^q*r < diam S → Tight S (36*r)

lemma exits (hn : Room n) {p p' : ℝ} (h : EndCost n aVol p) (h' : EndCost n aFix p')
    (cheap : EndCost n (9/10000) 8) (low : 143/10 ≤ q) (vol : p + 1/100 ≤ q) (fix : p' + 101/100 ≤ q-42/10) : Exits n q := by
  constructor
  · intro S r gen hr lev high
    exact Local.save_power hn (by norm_num [aVol]) (by norm_num [aVol,beta,Split.reachExponent])
      (by norm_num [beta,Split.reachExponent]) h cheap (by linarith) vol gen hr lev high
  intro S r gen hr lev hard
  by_contra bad
  apply hard.not_ge
  have v : 1 ≤ 36*r := by linarith
  have u : r ≤ 36*r := by linarith
  have small : 36 ≤ (n:ℝ)^(1/10:ℝ) := by
    rw [rpow_def_of_pos hn.pos]
    exact le_trans (by linarith only [hn.long]) (add_one_le_exp _)
  have paid : 36*r ≤ (n:ℝ)^(1/10:ℝ)*r :=
    mul_le_mul_of_nonneg_right small (zero_le_one.trans hr)
  rcases Local.quick_volume hn gen v (lev.radius u) bad with fast | high
  · apply fast.trans
    apply (mul_le_mul_of_nonneg_left paid (by positivity : 0 ≤ (n:ℝ)^11)).trans
    rw [←mul_assoc,←Real.rpow_natCast (n:ℝ) 11,←Real.rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hn.one.le
      (by push_cast; linarith)) (zero_le_one.trans hr)
  have t := le_mul_of_one_le_left (zero_le_one.trans v) (one_le_rpow hn.one.le (by norm_num : (0:ℝ) ≤ 41/10))
  apply (Local.afford_exit hn (by norm_num [aFix]) (by norm_num [aFix]) le_rfl h'
    (by linarith) fix gen (v.trans t) (lev.radius (u.trans t)) high).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left paid
    (by positivity : 0 ≤ (n:ℝ)^(41/10:ℝ))) (by positivity : 0 ≤ (n:ℝ)^(q-42/10))).trans
  rw [←mul_assoc ((n:ℝ)^(41/10:ℝ)),←mul_assoc,←Real.rpow_add hn.pos,←Real.rpow_add hn.pos,
    show q-42/10+(41/10+1/10) = q by ring]

lemma log_aVol : log (1/aVol) ≤ 1407/100 := by
  rw [show 1/aVol = (10000/7999:ℝ)*10^6 by norm_num [aVol]]
  exact (log_decimal 6 (by norm_num : (0:ℝ)<10000/7999)).trans (by norm_num)

lemma log_aFix : log (1/aFix) ≤ 7021/1000 := by
  rw [show 1/aFix = (10/9:ℝ)*10^3 by norm_num [aFix]]
  exact (log_decimal 3 (by norm_num : (0:ℝ)<10/9)).trans (by norm_num)

/-- Isolate precisely where the choice of powers costs an exponent K+1. -/
def Powers (n K : ℕ) : Prop :=
  ∀ {S : Finset (A n)} {R : ℝ}, 0 ≤ R → Level S R (start n) → Tight S ((n:ℝ)*R) →
    ∃ w m, Screen S ((n:ℝ)^(K+1)*R) K w m

lemma make_window {p : Parameters} (g : TunedGates p S R K) (powers : Powers n K) :
    Window p S ((n:ℝ)^(K+1)*R) := by
  have hn : 1 ≤ n := by linarith [g.large]
  have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn
  have hR := zero_le_one.trans g.base
  have hle : R ≤ (n:ℝ)^(K+1)*R := le_mul_of_one_le_left hR (one_le_pow₀ hn')
  have need : (n:ℝ)*R ≤ (n:ℝ)^(K+1)*R :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hn' (by omega)) hR
  have find (r : ℝ) (hr : (n:ℝ)^(K+1)*R ≤ r) (sep : Tight S (36*r)) :=
    powers hR g.initial (sep.mono ((need.trans hr).trans (le_mul_of_one_le_left
      (hR.trans (hle.trans hr)) (by norm_num))))
  refine ⟨g.large,g.rounding,g.base.trans hle,g.initial.radius hle,
    fun r hr => g.terminal r (hle.trans hr),?_,?_⟩
  · intro r hr k hk hl small hard
    obtain ⟨w,m,c⟩ := find r hr (g.fixed r (hle.trans hr) hard)
    exact c.increment r hr (g.fixed r (hle.trans hr) hard) hk
      (small.le.trans (rpow_le_rpow_of_exponent_le hn' p.d1)) hl
  intro r hr k hk hl small hard
  obtain ⟨w,m,c⟩ := find r hr (g.fixed r (hle.trans hr) hard)
  exact g.promote r (hle.trans hr) k hk hl small w m
    (c.usable r hr (g.fixed r (hle.trans hr) hard) hk
      (small.le.trans (rpow_le_rpow_of_exponent_le hn' p.d1)) hl) (g.fixed r (hle.trans hr) hard)

lemma window (hn : Room n) (hh : cutoff ≤ log (n:ℝ))
    (gen : Subgroup.closure (S : Set (A n)) = ⊤) (hr : 1 ≤ R)
    (level : Level S R (start n)) (hK : 2 ≤ K) (hScale : 8*((K:ℝ)+10) ≤ log (n:ℝ)) (powers : Powers n K) (exit : Exits n q) :
    Window (plan q) S ((n:ℝ)^(K+1)*R) := by
  have round : 2 ≤ (plan q).ζ * start n := by
    change 2 ≤ rates.ζ * start n
    rw [mul_comm]
    have t : 2/rates.ζ ≤ log (n:ℝ) := le_trans (by norm_num [rates,Split.advance]) hn.long
    exact (div_le_iff₀ rates.z0).mp (t.trans ((le_self_pow₀
      (by linarith only [hn.L] : 1 ≤ log (n:ℝ)) (by decide : (2:ℕ) ≠ 0)).trans (start_sq n)))
  have three : 3 ≤ n := le_trans (by decide) hn.size
  have hR := zero_le_one.trans hr
  refine make_window (p:=plan q) ?_ powers
  refine ⟨three,hScale,round,hr,level,?_,?_,?_⟩
  · intro r hs lev high
    rw [show (plan q).δ = beta by rfl] at high
    rw [show (plan q).finish = q by rfl]
    exact exit.high gen (hr.trans hs) lev high
  · intro r hs hard
    rw [show (plan q).finish = q by rfl] at hard
    exact exit.sep gen (hr.trans hs) (level.radius hs) hard
  intro r hs k hk hl small w m rich sep high slow
  have sign := (plan q).z0.le
  have kt := (plan q).nextLevel_le (round.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) sign))
  exact Split.jump hn.toLarge (divisor_room hh) (hR.trans hs) sep hk hK rich hl
    ⟨high,slow⟩ small kt (Nat.floor_le (by positivity : 0 ≤ (1+(plan q).ζ)*k))

end Diameter250
