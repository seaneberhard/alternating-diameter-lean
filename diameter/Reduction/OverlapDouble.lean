import Reduction.OverlapGram
import Reduction.OverlapGain
import Reduction.OverlapFour

/-!
# Two promotions with one transition threshold

All the hypotheses on the samples, the list sizes, and the transitions concern
the original ball. Only the law of the outer permutation changes in step two.
-/
noncomputable section
open Real Finset
namespace Babai.Alt.Overlap
open Classical
variable {n p q h k d : ℕ} {T : Type} {D : Finset T} {B C : Finset (A n)}
  {P : Tuples n p} {μ : Law B} {ρ : Law D} {E : T → A n → Prop}
  {J U L R τ β : ℝ} {u : Tuples n q → ℝ}

open Rates Vtlean.NonVN
variable {F : Finset (Fin n)} {s H w σ a r : ℝ} {S : Finset (A n)}

/-- A single heavy-entry threshold at every relevant degree. -/
def TailInput (B : Finset (A n)) (q : ℕ) (H σ : ℝ) : Prop :=
  ∀ h, q ≤ h → h ≤ 2*q → ∀ J ⊆ B, H ≤ (J.card:ℝ) → ∀ hj : J.Nonempty,
    (Law.uniform hj).Tail (Tuples n h) (threshold n h (2/100)) (decay n h σ)

/-- Finite numerical inequalities. The same bounds work for either step. -/
def Prices (n k q f b : ℕ) (s H w σ a : ℝ) : Prop :=
  ∀ p : ℕ, p+q ≤ 2*k →
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ h, q ≤ h → h ≤ 2*q →
        value n q h (2^4*(chargePins n f p)^2) (2*2^p)
          (threshold n h (2/100)) (decay n h σ) ≤ c) ∧
      s^4 * H / (b:ℝ) * (2^4*chargePins n f p) +
        w^p * √((2^4*chargePins n f p)*(countShapes q*c)) ≤
        (1/4:ℝ)^4*((f:ℝ)/(4*n))^p * rate n (2*k) a

structure Inputs (B : Finset (A n)) (F : Finset (Fin n)) (k q : ℕ)
    (s H w σ a : ℝ) : Prop where
  big : 4*k ≤ n
  room : 4*(k:ℝ) ≤ (n:ℝ)^(4/100:ℝ)
  start : 1 ≤ k
  many : (n:ℝ)^(47/100:ℝ) ≤ F.card
  enough : 4*k ≤ F.card
  report : Nonempty (Forecast B F s (B.card:ℝ) w)
  hpos : 0 < H
  cap : H ≤ (B.card:ℝ)
  width : 0 ≤ w
  budget : 0 ≤ s
  ratepos : 0 < a
  ratele : a ≤ 20
  tail : TailInput B q H σ
  price : Prices n k q F.card B.card s H w σ a

theorem layer {D' : Finset (A n)} {ξ : Law C}
    (cfg : Inputs B F k q s H w σ a)
    (hb : B.Nonempty) (len : ∀ v ∈ C, ∀ x ∈ B, v*x ∈ D')
    (startMix : μ.Mixes (Tuples n k) (precision n k))
    (dk : d ≤ 2*k)
    (hm : ξ.Mixes (Tuples n d) (precision n d))
    (top : p+q ≤ 2*k) (split : p ≤ 4*(k/2)) (cover : 2*p+6*q ≤ 3*d) :
    OnLayer (ξ.product (Law.uniform hb) len) (p+q) (rate n d a) := by
  have big := cfg.big
  have kp := cfg.start
  have nn : 1 ≤ n := by omega
  have one := Nat.one_le_cast (α:=ℝ) |>.mpr nn
  have fl := cfg.enough
  have fpos : 0 < (F.card:ℝ) := by exact_mod_cast (by omega : 0 < F.card)
  obtain ⟨rpt⟩ := cfg.report
  have packs := four (by omega) (by omega) hb kp startMix cfg.many cfg.enough rpt
    cfg.budget cfg.width split
  obtain ⟨c,hc,tests,price⟩ := cfg.price p top
  have up : rate n (2*k) a ≤ rate n d a := by
    unfold rate
    exact inv_anti₀ (by positivity)
      (rpow_le_rpow_of_exponent_le one (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr dk) cfg.ratepos.le))
  have fin := price.trans (mul_le_mul_of_nonneg_left up (by positivity))
  have cn : 0 ≤ countShapes q*c := by unfold countShapes; positivity
  refine batch_damp (U:=2^4*(chargePins n F.card p)^2) hb len cfg.hpos (by positivity)
    (pow_nonneg cfg.width _) cn fin ?_
  intro P
  obtain ⟨b⟩ := packs P
  refine ⟨b,?_⟩
  intro u hu off norm
  refine fibre_choice b.law B cfg.hpos cfg.cap
    (fun t J hj => ξ.mean (fun v => bit (b.E t v) * energy (gram (Law.uniform hj) (shifted u v))))
    (fun t _ _ => ξ.lower _ _ (fun v _ => mul_nonneg (bit_pos _) (energy_nonneg _))) ?_
  intro Js ready sub high
  have small : 2*(p:ℝ) ≤ (n:ℝ)^(4/100:ℝ) :=
    le_trans (by exact_mod_cast (by omega : 2*p ≤ 4*k)) cfg.room
  refine gram_average (by omega) (by omega) cover small hm hu norm off
    (by positivity) b.joint (fun t => Law.uniform (ready t)) hc ?_
  intro h lo hi
  exact ⟨_,_,threshold_nn _ _ _,fun t => cfg.tail h lo hi _ (sub t) (high t) (ready t),
    tests h lo hi⟩

def repetitions (a : ℝ) := ⌈44/a⌉₊

theorem promote {t : ℕ}
    (cfg : Inputs (ball S r) F k q s H w σ a)
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (orig : Level S r k) (level : Level S R d)
    (kd : k ≤ d) (dt : d ≤ t) (tk : t ≤ 2*k)
    (len : t ≤ 4*(k/2)+q) (cover : 2*t+4*q ≤ 3*d) :
    Level S ((repetitions a:ℝ)*(R+r)) t := by
  have kp := cfg.start
  have big := cfg.big
  have hn : 1 ≤ n := by omega
  have ht : t+2 ≤ n := by omega
  obtain ⟨_,μ₀,startMix⟩ := orig
  obtain ⟨_,ξ,hm⟩ := level
  have hb : (ball S r).Nonempty := ⟨1,one_ball _ _⟩
  have length : ∀ v ∈ ball S R, ∀ x ∈ ball S r, v*x ∈ ball S (R+r) :=
    fun _ hv _ hx => mem_ball_mul hR hr hv hx
  have base := (hm.damps.mono (precision_rate hn cfg.ratele)).right (Law.uniform hb) length
  have new : ∀ j, d < j → j ≤ t →
      OnLayer (ξ.product (Law.uniform hb) length) j (rate n d a) := by
    intro j dj jt
    let p := j-q
    have eq : j = p+q := by unfold p; omega
    rw [eq]
    exact layer cfg hb length startMix (by omega) hm (by omega) (by omega) (by omega)
  have dp := all_layers dt ht base new
  have nn : 0 ≤ rate n d a := by unfold rate; positivity
  obtain ⟨η,hη⟩ := iterate_damping _ (by positivity) nn dp (repetitions a)
  have en : 44 ≤ a*(repetitions a:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ cfg.ratepos).mp (Nat.le_ceil _)
  have ne : Nonempty (Tuples n t) := ⟨Fin.castLEEmb (by omega)⟩
  exact ⟨ht,η,hη.mixes (pow_nonneg nn _) (by unfold precision; positivity)
    (rate_power hn (by omega) (by omega) en)⟩

/-- Doubling in exactly two passes. There is no second call to a growth or
separation assumption. Every multiplier counts original generators. -/
theorem doubling (hk : 72 ≤ k) (hr : 0 ≤ r)
    (cfg : Inputs (ball S r) F k (k/24) s H w σ a)
    (orig : Level S r k) :
    Level S ((repetitions a:ℝ)*(2*(repetitions a:ℝ)+1)*r) (2*k) := by
  have first := promote (d:=k) (t:=7*k/5) cfg hr hr orig orig
    le_rfl (by omega) (by omega) (by omega) (by omega)
  have second := promote (t:=2*k) cfg hr (by positivity) orig first
    (by omega) (by omega) le_rfl (by omega) (by omega)
  exact second.radius (le_of_eq (by ring))

end Babai.Alt.Overlap
end
