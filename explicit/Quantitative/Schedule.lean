import Quantitative.Records

/-!
# Adjusting the number of samples to the cost of the next label

Write L = log n, E = log |B(r)| and Dᵢ = E − i L. At position i use the
intermediate size floor((E − 0.94 Dᵢ)/L). A record can afford roughly
Dᵢ/(γ E) samples under the slow growth hypothesis. This is more than
the number needed near the end. With P = log(32/δ), take γ = δ/(29P) and
vary the error parameter proportionally to γ E / Dᵢ.
-/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Scores
open Classical Nest Cube Joint Finish
variable {n k d m t i j u a b : ℕ}
  {p q N r s R ε δ γ E D L : ℝ}
  {S B C : Finset (A n)} {μ : Law B} {ν : Law C}

def priceLog (δ : ℝ) := -log (δ/32)
def progress (δ : ℝ) := δ/29/priceLog δ
def loss (δ E D : ℝ)  := 47/10*progress δ*E/D
def batchSize (z : ℝ) := ⌊(438/100)/z⌋₊

lemma low_log (dp : 0 < δ) (cap : δ ≤ 1/4) : 4 ≤ priceLog δ := by
  have b : (3:ℝ)^4 ≤ (δ/32)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith only [cap]
  have a := Real.log_le_log (by positivity) b
  rw [log_pow,log_inv] at a
  push_cast at a
  unfold priceLog
  linarith only [a,log_three]

lemma high_log (d0 : 1/10^7 ≤ δ) : priceLog δ ≤ 20 := by
  have ep : 0 < δ/32 := by linarith only [d0]
  have hi : (δ/32)⁻¹ ≤ 320000000 := by
    rw [inv_le_iff_one_le_mul₀ ep]
    linarith only [d0]
  have small := exp_one_way (8/3) 100 (by norm_num)
  norm_num at small
  have upper : (320000000:ℝ) ≤ exp 20 := by
    rw [show (20:ℝ) = ↑(20:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (320000000:ℝ) ≤ (8/3:ℝ)^20)
      (pow_le_pow_left₀ (by norm_num) small _)
  unfold priceLog
  rw [←log_inv,Real.log_le_iff_le_exp (by positivity)]
  exact hi.trans upper

lemma progress_pos (dp : 0 < δ) (cap : δ ≤ 1/4) : 0 < progress δ :=
  div_pos (by positivity) (by linarith only [low_log dp cap])

lemma progress_mul (dp : 0 < δ) (cap : δ ≤ 1/4) :
    progress δ * priceLog δ = δ/29 :=
  div_mul_cancel₀ _ (by linarith only [low_log dp cap] : 0 < priceLog δ).ne'

lemma progress_le (dp : 0 < δ) (cap : δ ≤ 1/4) : progress δ ≤ δ/29/4 :=
  div_le_div_of_nonneg_left (by positivity) (by norm_num) (low_log dp cap)

lemma samples (h : 0 < ε) :
    (batchSize ε:ℝ)*ε ≤ 438/100 ∧ 438/100 ≤ ((batchSize ε:ℝ)+1)*ε :=
  ⟨(le_div_iff₀ h).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _) |>.le⟩

lemma times (zp : 1/10^11 ≤ ε) :
    (batchSize ε:ℝ)+1 ≤ 5*10^11 := by
  have p : 0 < ε := by linarith only [zp]
  linarith only [(samples p).1,mul_le_mul_of_nonneg_left zp
    (Nat.cast_nonneg (α:=ℝ) (batchSize ε))]

theorem forcing (hn : Large n) (eps : 1/10^11 ≤ ε)
    (a : Nest.Range n k t u d) (e : d ≤ k-1)
    {μ : Law (ball S r)} (law : μ.Mixes (Tuples n k) (precision n k))
    (hr : 0 ≤ r) (far : Far S r)
    (cost : (n:ℝ)^2 * Nest.rate n k t u d ≤ 1/2*(n:ℝ)⁻¹)
    (space : (n:ℝ)/6 ≤ (n:ℝ)-t-1)
    (price : (batchSize ε:ℝ)*volume S (4*r)+u*log (n:ℝ)+2*log (n:ℝ) ≤
      ((batchSize ε:ℝ)+1)*volume S r)
    (hc : (ball S r).Nonempty) : control (Law.uniform hc) t (testLevel ε) := by
  have b := a.large
  by_contra h
  obtain ⟨T,hT,rho⟩ := choose_stable a e law cost (Law.uniform hc)
  have ht : (powersetCard t T).Nonempty := powersetCard_nonempty.mpr (hT ▸ a.ab.le)
  rw [←hT] at price
  have pos : 0 < ε := by linarith only [eps]
  have few := times eps
  have l := all_correct ht hc hn rho h space eps (m:=batchSize ε+1)
    (by rw [Nat.cast_succ];exact (samples pos).2)
    (by rw [Nat.cast_succ];exact few)
  have w := Scores.upper far hr b ht μ hc (rect_price (by omega) price)
  linarith only [l.trans w,show (10000:ℝ) ≤ n by exact_mod_cast hn.size]

namespace Budget
variable (h : Joint.Band n δ ε E)
include h

lemma slack (i : ℕ) (hi : ↑i * log (n:ℝ) ≤ (1-ε)*E) :
    ε*E ≤ E-i*log (n:ℝ) ∧ E-i*log (n:ℝ) ≤ E := by
  have l := h.large.plus
  exact ⟨by linarith only [hi],sub_le_self _ (by positivity)⟩

lemma bounds (d0 : 1/10^7 ≤ δ) (lo : ε*E ≤ D) (hi : D ≤ E) :
    1/10^11 ≤ loss δ E D := by
  have pd := (mul_pos h.ep h.pos).trans_le lo
  have e : 1/(640*10^7) ≤ progress δ := by
    have c := (progress_pos h.positive h.bound).le
    linarith only [d0,progress_mul h.positive h.bound,
      mul_le_mul_of_nonneg_left (high_log d0) c]
  unfold loss
  rw [le_div_iff₀ pd]
  linarith only [mul_le_mul_of_nonneg_right e h.pos.le,hi,h.pos]

lemma upper_count (d0 : 1/10^7 ≤ δ) (lo : ε*E ≤ D) (hi : D ≤ E) :
    (batchSize (loss δ E D):ℝ)*(progress δ*E) ≤ 935/1000*D := by
  have pd := (mul_pos h.ep h.pos).trans_le lo
  have v : loss δ E D * D = 47/10*(progress δ*E) := by
    unfold loss
    rw [div_mul_cancel₀ _ pd.ne',mul_assoc]
  have nz : 0 < loss δ E D := by linarith only [bounds h d0 lo hi]
  have b := mul_le_mul_of_nonneg_right (samples nz).1 pd.le
  rw [mul_assoc,v] at b
  linarith only [b,pd]

def intermediate (n : ℕ) (E D : ℝ) := ⌊(E-94/100*D)/log (n:ℝ)⌋₊

lemma sides (lo : ε*E ≤ D) (hi : D ≤ E) :
    E-94/100*D-log (n:ℝ) ≤ intermediate n E D * log (n:ℝ) ∧
      intermediate n E D * log (n:ℝ) ≤ E-94/100*D := by
  have l := h.large.plus
  have p := (mul_pos h.ep h.pos).trans_le lo
  unfold intermediate
  constructor
  · linarith only [(div_lt_iff₀ l).mp (Nat.lt_floor_add_one ((E-94/100*D)/log (n:ℝ)))]
  exact (le_div_iff₀ l).mp (Nat.floor_le (div_nonneg (by linarith only [p,hi]) l.le))

lemma price (d0 : 1/10^7 ≤ δ) (lo : ε*E ≤ D) (hi : D ≤ E) :
    (batchSize (loss δ E D):ℝ)*((1+progress δ)*E)+
        intermediate n E D * log (n:ℝ)+2*log (n:ℝ) ≤
      ((batchSize (loss δ E D):ℝ)+1)*E := by
  linarith only [upper_count h d0 lo hi,(sides h lo hi).2,h.extra,lo,h.large.plus]

lemma sets (hi : (i:ℝ)*log (n:ℝ) ≤ (1-ε)*E) :
    let u := intermediate n E (E-i*log (n:ℝ))
    Nest.Range n (start n) (i+1) u (Joint.degree n) ∧
    Joint.degree n ≤ start n-1 ∧
    (n:ℝ)^2*Nest.rate n (start n) (i+1) u (Joint.degree n) ≤ 1/2*(n:ℝ)⁻¹ ∧
    (n:ℝ)/6 ≤ (n:ℝ)-↑(i+1:ℕ)-1 := by
  let D := E-i*log (n:ℝ)
  let u := intermediate n E D
  have l := h.large.plus
  have b : ε*E ≤ D ∧ D ≤ E := slack h i hi
  have pd := (mul_pos h.ep h.pos).trans_le b.1
  have z := sides h b.1 b.2
  change E-94/100*D-log (n:ℝ) ≤ (u:ℝ)*log (n:ℝ) ∧ (u:ℝ)*log (n:ℝ) ≤ E-94/100*D at z
  have less : (u:ℝ)*log (n:ℝ) < E := by linarith only [z.2,pd]
  have slope : ↑(i+1:ℕ)*log (n:ℝ) ≤ (u:ℝ)*log (n:ℝ)-ε*E/25 := by
    have t : (i:ℝ)*log (n:ℝ) = E-D := by unfold D;ring
    rw [Nat.cast_succ]
    linarith only [t,z.1,b.1,h.extra,l]
  have tu : i+1 < u := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply lt_of_mul_lt_mul_right _ l.le
    linarith only [slope,mul_pos h.ep h.pos]
  have un : (u:ℝ) ≤ 76/100*n := le_of_mul_le_mul_right (less.le.trans h.upper) l
  have un' : u < n := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [un,h.large.pos])
  have ratio : (↑(i+1:ℕ):ℝ)/u ≤ 1-ε/25 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < u))]
    apply le_of_mul_le_mul_right _ l
    linarith only [slope,mul_le_mul_of_nonneg_left less.le h.ep.le]
  have g := Joint.cubic h.large
  have a := h.large.size
  have y := Nest.rate_bound (k:=start n) (m:=Joint.saving n)
    (by omega) (by omega) (h.power ratio)
  have c := (Joint.trial_budget h.large y).1
  unfold Joint.saving at g
  refine ⟨⟨by omega,h.large.room le_rfl,by omega,tu,un',Joint.cubic_pos h.large⟩,
    by omega,c,?_⟩
  linarith only [un,Nat.cast_lt (α:=ℝ) |>.mpr tu,show (10000:ℝ) ≤ n by exact_mod_cast a]

end Budget

end Babai.Alt.Scores
