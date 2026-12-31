import Ten.WindowBounds
import Ten.OrdinaryChain

/-!
# Rounding the tuple lengths in an ordinary step

The smaller and larger increments are rounded up separately. The margin
between the two rates is fixed before n is chosen.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Rise

def rate (m : ℕ) (i : ℝ) : ℝ := 1 / (2*(m:ℝ)+i)

structure Margin (m : ℕ) (x δ : ℝ) : Prop where
  pos : 0 < δ
  height : δ * ((m:ℝ)+2) ≤ x
  first : δ * ((m:ℝ)+1) ≤ rate m 5 * x
  middle : 2 * δ ≤ (rate m 5 - rate m 6) * x
  last : δ ≤ (rate m 4 - rate m 5) * x

theorem pickMargin (m : ℕ) {x : ℝ} (hx : 0 < x) : ∃ δ, Margin m x δ := by
  have a : rate m 6 < rate m 5 := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have b : rate m 5 < rate m 4 := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  let d₁ := x / ((m:ℝ)+2)
  let d₂ := rate m 5 * x / ((m:ℝ)+1)
  let d₃ := (rate m 5-rate m 6) * x / 2
  let d₄ := (rate m 4-rate m 5) * x
  have ha := sub_pos.mpr a
  have hb := sub_pos.mpr b
  let δ := min (min d₁ d₂) (min d₃ d₄)
  have h₁ : δ ≤ min d₁ d₂ := min_le_left _ _
  have h₂ : δ ≤ min d₃ d₄ := min_le_right _ _
  refine ⟨δ,?_,?_,?_,?_,h₂.trans (min_le_right _ _)⟩
  · have h5 : 0 < rate m 5 := by unfold rate;positivity
    dsimp only [δ,d₁,d₂,d₃,d₄]
    positivity
  · exact (le_div_iff₀ (by positivity)).mp (h₁.trans (min_le_left _ _))
  · exact (le_div_iff₀ (by positivity)).mp (h₁.trans (min_le_right _ _))
  · have h : δ ≤ (rate m 5 - rate m 6) * x / 2 := h₂.trans (min_le_left _ _)
    linarith only [h]

namespace Margin
variable {m : ℕ} {δ x L : ℝ}

theorem leHeight (b : Margin m x δ) : δ ≤ x := by
  nlinarith only [b.height,b.pos,Nat.cast_nonneg (α:=ℝ) m]

theorem increment {t : ℕ} (b : Margin m x δ) (w : Room m δ L)
    (ht : L^22 ≤ (t:ℝ)) {y : ℝ} (hy : x ≤ y) :
    (m:ℝ)+1 ≤ rate m 5 * y * t ∧
    1 + rate m 6 * y * t + δ*t ≤ rate m 5 * y * t ∧
    rate m 5 * y * t + 1 ≤ rate m 4 * y * t := by
  have hL := w.pos
  have hd := b.pos
  have hp : 0 < rate m 5 := by unfold rate;positivity
  have hi : 0 ≤ rate m 4 - rate m 5 := by
    apply sub_nonneg.mpr
    exact (one_div_lt_one_div_of_lt (by positivity) (by linarith)).le
  have hj : 0 ≤ rate m 5 - rate m 6 := by
    apply sub_nonneg.mpr
    exact (one_div_lt_one_div_of_lt (by positivity) (by linarith)).le
  have hδ : 1 ≤ δ*t :=
    (show 1 ≤ δ*L by linarith only [w.slack]).trans
      (mul_le_mul_of_nonneg_left (largeT w.one ht) hd.le)
  have f := b.first.trans (mul_le_mul_of_nonneg_left hy hp.le)
  have g := b.middle.trans (mul_le_mul_of_nonneg_left hy hj)
  have e := b.last.trans (mul_le_mul_of_nonneg_left hy hi)
  have ht0 := Nat.cast_nonneg (α:=ℝ) t
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right f ht0,
      mul_le_mul_of_nonneg_right hδ (show 0 ≤ (m:ℝ)+1 by positivity)]
  · linarith only [mul_le_mul_of_nonneg_right g ht0,hδ]
  · linarith only [mul_le_mul_of_nonneg_right e ht0,hδ]

end Margin

/-- m+1 blocks fit in the enlarged tuple. -/
theorem fitSlots {m t j h : ℕ} (hj : (m:ℝ)+1 ≤ j)
    (hh : (h:ℝ) ≤ (t:ℝ) / ((m:ℝ)+1) + 1) : (m+1)*h ≤ t+j := by
  have e := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (m:ℝ)+1)
  rw [mul_add,mul_div_cancel₀ _ (by positivity),mul_one] at e
  exact_mod_cast e.trans (add_le_add_right hj _)

theorem capSlots {m t j h : ℕ} {y : ℝ} (hy : y ≤ 1)
    (hj : (j:ℝ) ≤ rate m 4 * y * t) (hh : (t:ℝ) / ((m:ℝ)+1) ≤ h) :
    j ≤ h ∧ 2*j ≤ t ∧ m*j ≤ t := by
  have hp : 0 < rate m 4 := by unfold rate;positivity
  have u := hj.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy hp.le) (Nat.cast_nonneg (α:=ℝ) t))
  rw [mul_one,rate,one_div,inv_mul_eq_div] at u
  have v := (le_div_iff₀ (by positivity)).mp u
  have h' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) m)
  have hj0 := Nat.cast_nonneg (α:=ℝ) j
  refine ⟨?_,?_,?_⟩
  · have jh := (le_div_iff₀ (by positivity : (0:ℝ) < m+1)).mpr
      (by linarith only [h',hj0,v] : (j:ℝ)*((m:ℝ)+1) ≤ t)
    exact_mod_cast jh.trans hh
  · exact_mod_cast (show 2*(j:ℝ) ≤ t by linarith only [h',hj0,v])
  · exact_mod_cast (show (m:ℝ)*j ≤ t by linarith only [h',hj0,v])

end Ten.Rise
end

/-!
## A definite gain in log log length

The first logarithm turns the tuple increment into a multiple of the
current height. A second application gives a uniform gain.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Rise

theorem gainLog {x y c d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 0 < d)
    (step : x + 1/d*c*x ≤ y) :
    1/(d+1)*c ≤ log y - log x := by
  refine le_trans ?_ (logLower hx hy)
  rw [le_sub_comm,div_le_iff₀ hy]
  have h : 0 ≤ 1 - 1/(d+1)*c := by
    rw [sub_nonneg,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left step h)
  have e := mul_nonneg hc.le (sub_nonneg.mpr hc')
  field_simp
  linarith only [e]

theorem gainDouble {m t v : ℕ} {L : ℝ} (hL : 1 ≤ L)
    (ht : 0 < (t:ℝ)) (h : 0 < log (t:ℝ)) (h' : log (t:ℝ) ≤ L)
    (step : (t:ℝ) + rate m 6 * (log (t:ℝ)/L) * t ≤ v) :
    1 / (2*(m:ℝ)+8) ≤ L * (log (log (v:ℝ)) - log (log (t:ℝ))) := by
  have lp : 0 < L := h.trans_le h'
  unfold rate at step
  have ge : (t:ℝ) ≤ v := (le_add_of_nonneg_right (by positivity)).trans step
  have first := gainLog ht (ht.trans_le ge) (div_pos h lp)
    ((div_le_one lp).mpr h') (by positivity) step
  have hv := h.trans_le (log_le_log ht ge)
  have f : log (t:ℝ) + 1/(2*(m:ℝ)+7) * (1/L) * log t ≤ log v := by
    rw [mul_assoc (1 / (2*(m:ℝ)+7)),one_div L,inv_mul_eq_div]
    rw [show 2*(m:ℝ)+6+1 = 2*m+7 by ring] at first
    linarith only [first]
  have second := gainLog h hv (by positivity) ((one_div_le_one_div_of_le zero_lt_one hL).trans
    (by norm_num : (1:ℝ)/1 ≤ 1)) (by positivity) f
  rw [show 2*(m:ℝ)+7+1 = 2*m+8 by ring, ← div_eq_mul_one_div] at second
  rw [mul_comm L]
  exact (div_le_iff₀ lp).mp second

def unitCost (m : ℕ) (t : ℕ) := exp ((((m:ℝ)+1)/(m+2))*log (t:ℝ))

theorem unitGap {m t : ℕ} {x L δ : ℝ} (b : Margin m x δ) (hL : 0 < L)
    (ht : x * L ≤ log (t:ℝ)) :
    1 ≤ unitCost m t ∧ log (unitCost m t) + δ*L ≤ log (t:ℝ) := by
  have hx := b.pos.trans_le b.leHeight
  have hp := (mul_pos hx hL).trans_le ht
  unfold unitCost
  constructor
  · exact Real.one_le_exp_iff.mpr (by positivity)
  · rw [Real.log_exp]
    have h := (mul_le_mul_of_nonneg_right b.height hL.le).trans ht
    field_simp
    linarith only [h]

theorem growPower {m n t j h : ℕ} {L : ℝ} (hn : 0 < n) (hL : 0 < L)
    (ht : 0 < log (t:ℝ)) (scale : log (4*(n:ℝ)) = L)
    (size : 2*(t+j) ≤ n)
    (length : (j:ℝ) ≤ rate m 4 * (log (t:ℝ) / L) * t)
    (slots : (t:ℝ) / ((m:ℝ)+1) ≤ h) :
    (2*(n:ℝ) + ((t+j:ℕ):ℝ))^(2*j) ≤ (unitCost m t)^h := by
  have aux : log (2*(n:ℝ) + ((t+j:ℕ):ℝ)) ≤ L := by
    rw [← scale]
    exact log_le_log (by positivity) (by exact_mod_cast (show 2*n+(t+j) ≤ 4*n by omega))
  unfold unitCost
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,log_exp]
  push_cast
  push_cast at aux
  calc
    _ ≤ 2 * (j:ℝ) * L := mul_le_mul_of_nonneg_left aux (by positivity)
    _ ≤ 2 * (rate m 4 * (log (t:ℝ) / L) * t) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left length (by positivity)) hL.le
    _ = (t:ℝ)/((m:ℝ)+1) * ((((m:ℝ)+1)/(m+2))*log (t:ℝ)) := by
      unfold rate
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right slots (by positivity)

end Ten.Rise
end

/-!
## Ordinary trace steps with no scalar certificate as an input

The same slack and the same lower threshold for n work throughout a
range of tuple lengths.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Rise

open Ten.Climb Ten.Twist

structure Transition (n m t : ℕ) (L : ℝ) where
  v : ℕ
  step : Step n m t v
  larger : t < v
  space : v ≤ n
  gain : 1/(2*(m:ℝ)+8) ≤ L * (log (log (v:ℝ)) - log (log (t:ℝ)))

def takeStep {n m t : ℕ} {x L δ : ℝ} (b : Margin m x δ) (w : Room m δ L)
    (scale : log (4*(n:ℝ)) = L) (tp : 0 < t)
    (ht : x * L ≤ log (t:ℝ)) (small : 3*t ≤ n) :
    Transition n m t L := by
  let y := log (t:ℝ) / L
  have hL := w.pos
  have hn : 0 < n := by omega
  have hx := b.pos.trans_le b.leHeight
  have hlog := (mul_pos hx hL).trans_le ht
  have hi : log (t:ℝ) ≤ L := by
    rw [← scale]
    exact log_le_log (by positivity) (by exact_mod_cast (show t ≤ 4*n by omega))
  have low : x ≤ y := (le_div_iff₀ hL).mpr ht
  have hy : 0 < y := hx.trans_le low
  have high : y ≤ 1 := (div_le_one hL).mpr hi
  have enough := w.length (by positivity : 0 < (t:ℝ))
    ((mul_le_mul_of_nonneg_right b.leHeight hL.le).trans ht)
  let j := ⌈rate m 5 * y * t⌉₊
  let i := ⌈rate m 6 * y * t⌉₊
  let h := ⌈(t:ℝ) / ((m:ℝ)+1)⌉₊
  have rh : 0 < rate m 5 := by unfold rate; positivity
  have rl : 0 < rate m 6 := by unfold rate; positivity
  have h₁ : rate m 5 * y * t ≤ (j:ℝ) := Nat.le_ceil _
  have h₂ : (j:ℝ) < rate m 5 * y * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have g₁ : rate m 6 * y * t ≤ (i:ℝ) := Nat.le_ceil _
  have g₂ : (i:ℝ) < rate m 6 * y * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have ip : 0 < i := Nat.ceil_pos.mpr (by positivity)
  have jp : 0 < j := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨lo,mid,hi'⟩ := b.increment w enough low
  have hg : (i:ℝ) + δ*t ≤ (j:ℝ) := by linarith only [g₂,mid,h₁]
  have hd := w.hd
  have ij : i ≤ j := by
    exact_mod_cast (show (i:ℝ) ≤ j from (le_add_of_nonneg_right (by positivity)).trans hg)
  have stop : t+i ≤ t+j := by omega
  have h₃ : (t:ℝ) / ((m:ℝ)+1) ≤ h := Nat.le_ceil _
  have hh := fitSlots (lo.trans h₁)
    (show (h:ℝ) ≤ (t:ℝ) / ((m:ℝ)+1) + 1 from (Nat.ceil_lt_add_one (by positivity)).le)
  obtain ⟨cap,double,speed⟩ := capSlots high (h₂.le.trans hi') h₃
  have space : 2*(t+j) ≤ n := by omega
  have speed' : m*(t+i-t) ≤ t := by
    rw [Nat.add_sub_cancel_left]
    exact (Nat.mul_le_mul_left m ij).trans speed
  have gr := growPower hn hL hlog scale space (h₂.le.trans hi') h₃
  have sep : ((t+i:ℕ):ℝ) + δ*t ≤ ((t+j:ℕ):ℝ) := by
    push_cast
    linarith only [hg]
  have gain := gainDouble (m:=m) (v:=t+i) w.one (by positivity) hlog hi
    (by push_cast;exact add_le_add_right g₁ _)
  obtain ⟨unit,gap⟩ := unitGap b hL ht
  exact ⟨t+i,makeWindow w scale enough hh cap jp space (by omega) stop speed' unit gr gap sep,
    by omega,by omega,gain⟩

theorem available {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 0 < t → x * log (4*(n:ℝ)) ≤ log (t:ℝ) →
      3*t ≤ n → Nonempty (Transition n m t (log (4*(n:ℝ)))) := by
  obtain ⟨δ,b⟩ := pickMargin m hx
  filter_upwards [eventualRoom hm b.pos] with n w
  intro t tp ht small
  exact ⟨takeStep b w rfl tp ht small⟩

end Ten.Rise
end

#print axioms Ten.Rise.pickMargin
#print axioms Ten.Rise.capSlots
#print axioms Ten.Rise.gainDouble
#print axioms Ten.Rise.growPower
#print axioms Ten.Rise.available
