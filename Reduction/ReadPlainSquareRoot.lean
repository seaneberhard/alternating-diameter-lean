import Reduction.ReadPlainSuborbit
import Reduction.ReadPlainCompleteCopies
import Reduction.ReadPlainCentral
import Reduction.ReadPlainCopies
import Reduction.ReadSquareRoot

/-! §5. The two patterns use the same involution in the current permutation
group. Only the numerical estimates are shared with ReadSquareRoot.
The centralisers, restrictions and lifts use the original generators. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain

variable {n k q : ℕ} {S : Finset (Perms n)} {a : Perms n} {r β η : ℝ}

/-- Lemma 5.7, (5.6). Compare the two complete patterns before using the all-fixed pattern.
Here q is the initial logarithmic level K of the additive phase. -/
theorem involutionSquareRoot (hn : Large n) (hr : 0 ≤ r) (lev : Level S r k)
    (ha : a ∈ ball S r) (sq : a^2 = 1)
    (hf : q-2 ≤ (fixed a).card) (hm : n < 4*(moved a).card)
    (hq : 16 ≤ q) (hqk : q ≤ k) (top : k ≤ start n)
    (hβ : 0 < β) (hβ' : β ≤ 1) (scale : 20 ≤ β*log (n:ℝ))
    (hη : η ≤ β/100000)
    (fail : volume S (8*r) < k*log (n:ℝ) + η*q*log (n:ℝ)) :
    let f := (fixed a).card
    let Y := commuters S (2*r) a
    let Δ := η*q*log (n:ℝ) + 1
    49/100 * log (n:ℝ) ≤ log (f:ℝ) ∧
    log (f:ℝ) ≤ 51/100 * log (n:ℝ) ∧
    (1 - β/2) * k * log (f:ℝ) ≤ log (Y.card:ℝ) ∧
    Δ ≤ β/2 * k * log (f:ℝ) ∧
    |2*log (f:ℝ) - log (n:ℝ)| < 2/100 * log (n:ℝ) ∧
    (n:ℝ)^(49/100:ℝ) ≤ f ∧ (f:ℝ) ≤ (n:ℝ)^(51/100:ℝ) ∧
    (f:ℝ)^((1 - β/2)*k) ≤ Y.card := by
  intro f Y Δ
  have hk : 1 ≤ k := by omega
  have fp : 0 < f := by unfold f; omega
  have fpos : 0 < (f:ℝ) := Nat.cast_pos.mpr fp
  obtain ⟨wide, room⟩ := Reading.copyLevelRoom hn hk top
  have small : volume S (8*r) ≤ log (n.descFactorial k : ℝ) + Δ := by
    unfold Δ
    linarith only [fail, Plain.logDescSharp hk room]
  obtain ⟨U,V,patU,patV,hu,hv,up,vp,lo,hi⟩ :=
    Plain.Copies.complete_ratio_perms sq hq hqk wide hf hm
  have u := Plain.copyBounds (pat:=patU) hr lev hk small ha up hu
  have v := Plain.copyBounds (pat:=patV) hr lev hk small ha vp hv
  have e : |2*log (f:ℝ) - log (n:ℝ)| < 2/100 * log (n:ℝ) :=
    (Reading.copyRatioLog (by omega : 0 < n) fp (by omega : 0 < q/4)
      (card_pos.mpr up) (card_pos.mpr vp) lo hi u v).trans_lt
      (Reading.copyRatioPrice hn hq (by linarith only [hη, hβ'] : η ≤ 1/100000))
  obtain ⟨l,h⟩ := abs_lt.mp e
  have low : 49/100 * log (n:ℝ) ≤ log (f:ℝ) := by linarith only [l]
  have high : log (f:ℝ) ≤ 51/100 * log (n:ℝ) := by linarith only [h]
  have fits := Reading.fixedRoom hn hk top fp low
  have count := Plain.fixedCopyBounds hr lev hk small ha (by change k ≤ f; omega)
  have p := Reading.fixedCopyPrice hn hk hqk hβ scale hη low
  obtain ⟨cost, loss, bound⟩ := Reading.fixedCopyYield hk fits p count.1
  refine ⟨low, high, cost, loss, e, ?_, ?_, bound⟩
  · apply (log_le_log_iff (rpow_pos_of_pos hn.pos _) fpos).mp
    rwa [log_rpow hn.pos]
  · apply (log_le_log_iff fpos (rpow_pos_of_pos hn.pos _)).mp
    rwa [log_rpow hn.pos]

/-- The first failure, with the involution obtained by taking half a power,
supplies the generators on which induction restarts. The original coefficient
of log² survives with log 2 in reserve. No parity restriction is imposed. -/
theorem involutionSuborbit {A₀ C : ℝ} {b : ℕ}
    (hn : Large n) (hr : 0 ≤ r) (lev : Level S r k)
    (ha : a ∈ ball S r) (sq : a^2 = 1)
    (hf : q-2 ≤ (fixed a).card) (hm : n < 4*(moved a).card)
    (bp : 1 ≤ b) (budget : 100*(b:ℝ)*β ≤ 1) (hβ : 0 < β)
    (hp : 0 < η) (he : η ≤ β/100000) (hc : 1000/η ≤ C)
    (qdef : q = ⌈C * log (n:ℝ)⌉₊) (qk : q ≤ k)
    (kt : k ≤ ⌈25 * log (n:ℝ)^2 / log (log (n:ℝ))⌉₊)
    (fail : volume S (8*r) < k*log (n:ℝ) + η*q*log (n:ℝ))
    (ab : 0 ≤ A₀) (startVol : A₀*log (n:ℝ)^2 ≤ volume S (8*r)) :
    ∃ (m : ℕ) (e : Tuples n m) (T : Finset (Perms m)),
      b ≤ m ∧ 44/100*log (n:ℝ) ≤ log (m:ℝ) ∧ log (m:ℝ) ≤ 51/100*log (n:ℝ) ∧
      A₀*log (m:ℝ)^2 + log 2 ≤ volume T 1 ∧
      (∀ t ∈ T, ∃ w ∈ ball S (4*r), ∀ i, w (e i) = e (t i)) ∧
      (∀ P : Finset (Fin m), P.card < b → ∀ Q ⊆ univ \ P, Q.Nonempty →
        2*Q.card ≤ m → ∃ t ∈ T, (∀ i ∈ P, t i = i) ∧ ∃ x ∈ Q, t x ∉ Q) := by
  obtain ⟨hq,top,scale,_,depth,small⟩ := Reading.copyInterval hn bp budget hβ hp he hc qdef qk kt
  obtain ⟨low,high,many,_⟩ :=
    Plain.involutionSquareRoot hn hr lev ha sq hf hm hq qk top hβ small scale he fail
  have cost : η*q ≤ β/100000*k :=
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) q)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr qk) (by positivity))
  have failure : volume S (8*r) ≤ k*log (n:ℝ) + β/100000*k*log (n:ℝ) :=
    fail.le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right cost hn.plus.le))
  exact Plain.Suborbit.extract_suborbit (a:=a) hn hr top lev bp depth budget scale failure
    low high many ab startVol

#print axioms Babai.Alt.Reading.Plain.involutionSquareRoot
#print axioms Babai.Alt.Reading.Plain.involutionSuborbit

end Babai.Alt.Reading.Plain
end
