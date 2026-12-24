import Improved.Sparse
import Quantitative.Wide
import Improved.Partial

/-!
# Two separate records

In the first test the prefix is recorded exactly. In the second it
only has to lie on a list. Both estimates apply on the unit ball.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

variable {B C : Finset (A n)} {μ : Law B} {hB : B.Nonempty}
  {a b c H l s prob : ℝ} {event : A n → A n → Prop}

open Rates
variable {d : ℕ} {M τ β z x : ℝ} {F : Finset (Fin n)}

structure Scope (μ : Law B) (p k : ℕ) : Prop where
  plus : k+2 ≤ n
  large : 2*k ≤ n
  pk : p ≤ k
  pos : 1 ≤ k
  mix : μ.Mixes (Tuples n k) (precision n k)

lemma exact_saving (r : Scope μ p k) (hu : Valid P u) (norm : energy u ≤ 1)
    (le : d ≤ p) (cap : d+q ≤ k) (hM : 0 < M)
    (sum : ∑ y, |u y| ≤ M) (ht : 0 ≤ τ) (hb : 0 ≤ β)
    (hh : 0 < H) (hs : 0 ≤ s) (hc : 0 ≤ c) (bill : (n:ℝ)^p * H ≤ B.card*s)
    (price : s*(2*chargePins n p p) + spikeLoss n p p d M τ β ≤ singleProb n p*c)
    (tail : ∀ T ⊆ B, H ≤ (T.card:ℝ) → ∀ h : T.Nonempty,
      (Law.uniform h).Tail (Tuples n q) τ β) :
    Saving μ hB P u c := by
  have hk := r.plus
  have hp := r.pk
  have large := r.large
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have low := exact_record P (Babai.Alt.marginal r.mix hk hp) (half_precision hk r.pos)
    (by omega) (by omega) hh.le bill
  have nz := chargePins_nn n p p
  have nz' := chargePins_nn n p d
  have nn : 0 ≤ spikeLoss n p p d M τ β := by unfold spikeLoss;positivity
  refine from_record low (by unfold singleProb;positivity) nn zero_le_one hh.le
    (by rw [one_mul];exact price) (by positivity) hc norm ?_
  intro V _ T sub big
  have h : T.Nonempty := card_pos.mp (Nat.cast_pos.mp (hh.trans_le big))
  obtain ⟨w,ok,avg⟩ := sparse_bound hk large le cap hp r.mix
    (by unfold precision;positivity) (precision_lt r.pos (by omega)).le (ticket P V)
    hu.2 norm sum (tail T sub big h) hb ht hM
  rw [ticket_size] at avg
  exact ⟨w,fun v _ _ => ⟨(ok v).1,(uniform_second _ _).mp (ok v).2⟩,avg⟩

lemma dense_cost (r : Scope μ p k) (hu : Valid P u) (norm : energy u ≤ 1)
    (hM : 0 < M) (bound : ∀ y, |u y| ≤ M⁻¹) (F : Finset (Fin n)) (hh : C.Nonempty)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (tests : MatrixTests (Law.uniform hh) k p q F.card M 0 z)
    (price : 2*chargePins n F.card p*(countShapes q*z) ≤ a^2) :
    Cost μ (pin P F) C (shifted u) a := by
  have small (y) : spikes M u y = 0 := ite_eq_right (not_lt.mpr (bound y))
  have mix : μ.mean (fun v => bit (pin P F v) *
      energy (mixedTerm (Law.uniform hh) M u v)) ≤ 0 := by
    simp only [mixedTerm,cross,shifted,energy,small,zero_mul,Law.const,zero_pow (by decide : 2 ≠ 0),
      sum_const_zero,mul_zero,le_refl]
  have avg := gram_average r.plus r.large r.pk r.pos r.mix hu.1 norm hu.2 F hM hz tests mix
  have hk := r.plus
  have hp := r.pk
  have large := r.large
  have mass := pin_upper (by omega) (by omega) P F (Babai.Alt.marginal r.mix hk hp)
    (precision_lt r.pos (by omega)).le
  exact Cost.of_gram hh mass ha price avg

lemma list_saving (r : Scope μ p k) (hu : Valid P u) (norm : energy u ≤ 1)
    (hM : 0 < M) (bound : ∀ y, |u y| ≤ M⁻¹)
    (hh : 0 < H) (hs : 0 ≤ s) (hc : 0 ≤ c) (hl : 0 ≤ l)
    (many : 0 < F.card) (wide : 512*p ≤ F.card) (high : 512*1024^p ≤ (n:ℝ)^x)
    (report : PartialForecast B F s H l)
    (ha : 0 ≤ a) (hz : 0 ≤ z)
    (square : 2*chargePins n F.card p*(countShapes q*z) ≤ a^2)
    (price : s*(2*chargePins n F.card p) + l^p*a ≤ cost n (chargePins n F.card p) (-x)*c)
    (tests : ∀ T ⊆ B, H ≤ (T.card:ℝ) → ∀ h : T.Nonempty,
      MatrixTests (Law.uniform h) k p q F.card M 0 z) :
    Saving μ hB P u c := by
  have hk := r.plus
  have hp := r.pk
  have large := r.large
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have low := report.predicts P (by omega) high wide (by omega)
    (Babai.Alt.marginal r.mix hk hp) (half_precision hk r.pos)
  have nz := chargePins_nn n F.card p
  refine from_record low (by unfold cost chargePins;positivity) ha (pow_nonneg hl _)
    hh.le price (by positivity) hc norm ?_
  intro V _ T sub big
  have h : T.Nonempty := card_pos.mp (Nat.cast_pos.mp (hh.trans_le big))
  exact dense_cost r hu norm hM bound _ h ha hz (by rw [moved_card]; exact tests T sub big h)
    (by rw [moved_card];exact square)

end Diameter250.Split
