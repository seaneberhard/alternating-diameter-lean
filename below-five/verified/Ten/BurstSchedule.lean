import Ten.BurstParameters
import Ten.WindowBounds

/-!
# The path of tuple lengths in one acceleration block

The log of the ratio of the last length to the first lies between two
finite sums. Every longer tuple in the calculation obeys the same upper
bound. The sums use the initial height y and its upper bound Y.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Burst

open Finset

def lengths (θ y : ℝ) (m s : ℕ) : ℕ → ℕ
  | 0 => s
  | i+1 => newLength (lengths θ y m s i) (rate θ (m+i) y)

def charge (θ c y : ℝ) (m i : ℕ) := - log (1-c*rate θ (m+i) y)

def tally (θ c y : ℝ) (m k : ℕ) := ∑ i ∈ range k, charge θ c y m i

variable {θ c x y Y δ : ℝ} {b s m k i : ℕ}

theorem tallyStep (θ c y : ℝ) (m i : ℕ) :
    tally θ c y m (i+1) = tally θ c y m i + charge θ c y m i := by
  simp only [tally,sum_range_succ]

theorem chargePos (a : Band x Y θ δ b) (h : x ≤ y) (h' : y ≤ Y)
    (hc : 0 < c) (hc' : c ≤ 1) (m i : ℕ) : 0 < charge θ c y m i := by
  have hy := a.left.trans_le h
  have ht : 0 < θ := by linarith only [a.low]
  have hp : 0 < rate θ (m+i) y := by unfold rate; positivity
  have e : c*rate θ (m+i) y ≤ 1/4 :=
    (mul_le_of_le_one_left hp.le hc').trans (a.tight h')
  exact neg_pos.mpr (log_neg (by linarith only [e])
    (sub_lt_self _ (mul_pos hc hp)))

theorem tallyMono (a : Band x Y θ δ b) (h : x ≤ y) (h' : y ≤ Y)
    (hc : 0 < c) (hc' : c ≤ 1) (m : ℕ) :
    Monotone (tally θ c y m) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [tallyStep]
  exact le_add_of_nonneg_right (chargePos a h h' hc hc' m i).le

theorem rangeUpper (a : Band x Y θ δ b) (h : y ≤ Y)
    (hr : Rounded s (rate θ (m+i) y) δ) :
    (longer s (rate θ (m+i) y):ℝ) ≤ (s:ℝ)*exp (charge θ 0.99999 Y m i) := by
  have far : rate θ (m+i) Y ≤ 1/4 := a.tight le_rfl
  have hp : 0 < 1-0.99999*rate θ (m+i) Y := by linarith only [far]
  rw [charge,exp_neg,exp_log hp,← div_eq_mul_inv,le_div_iff₀ hp]
  refine le_trans ?_ hr.top
  exact mul_le_mul_of_nonneg_left (by linarith only [a.over h (m+i)]) (by positivity)

theorem rangeLower (a : Band x Y θ δ b) (h : y ≤ Y)
    (hr : Rounded s (rate θ (m+i) y) δ) :
    (s:ℝ)*exp (charge θ 0.99997 y m i) ≤ (newLength s (rate θ (m+i) y):ℝ) := by
  have e : rate θ (m+i) y ≤ 1/4 := a.tight h
  have hp : 0 < 1-0.99997*rate θ (m+i) y := by linarith only [e]
  rw [charge,exp_neg,exp_log hp,← div_eq_mul_inv,div_le_iff₀ hp]
  exact hr.bottom

def longSlot (θ y : ℝ) (m s i : ℕ) :=
  longer (lengths θ y m s i) (rate θ (m+i) y)

structure Route (θ y Y δ : ℝ) (m s k : ℕ) : Prop where
  least : ∀ i ≤ k, s ≤ lengths θ y m s i
  round : ∀ i < k, Rounded (lengths θ y m s i) (rate θ (m+i) y) δ
  over : ∀ i < k, (longSlot θ y m s i:ℝ) ≤ (s:ℝ)*exp (tally θ 0.99999 Y m k)
  finish : (s:ℝ)*exp (tally θ 0.99997 y m k) ≤ (lengths θ y m s k:ℝ)
  cap : (lengths θ y m s k:ℝ) ≤ (s:ℝ)*exp (tally θ 0.99999 Y m k)

theorem route (a : Band x Y θ δ b) (h : x ≤ y) (h' : y ≤ Y)
    (hs : 6000 ≤ δ*s) (hb : m+k ≤ b) : Route θ y Y δ m s k := by
  induction k with
  | zero =>
    refine ⟨?_,by simp,by simp,?_,?_⟩ <;> simp [lengths,tally]
  | succ i ih =>
    have old := ih (by omega)
    have ht := old.least i le_rfl
    have mid := a.mid (show m+i ≤ b by omega) h
    have r := roundPair a.pos mid (a.tight h')
      (hs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) a.pos.le))
    have mx : (longSlot θ y m s i:ℝ) ≤ (s:ℝ)*exp (tally θ 0.99999 Y m (i+1)) := by
      rw [tallyStep,exp_add,← mul_assoc]
      exact (rangeUpper a h' r).trans (mul_le_mul_of_nonneg_right old.cap (exp_pos _).le)
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | lt
      · exact ht.trans r.start
      · exact old.least j (by omega)
    · intro j hj
      rcases Nat.eq_or_lt_of_le (show j ≤ i by omega) with rfl | lt
      · exact r
      · exact old.round j lt
    · intro j hj
      rcases Nat.eq_or_lt_of_le (show j ≤ i by omega) with rfl | lt
      · exact mx
      · exact (old.over j lt).trans (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (tallyMono a (h.trans h') le_rfl (by norm_num) (by norm_num)
            m (Nat.le_succ i))) (by positivity))
    · rw [tallyStep,exp_add,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right old.finish (exp_pos _).le).trans (rangeLower a h' r)
    · exact le_trans (Nat.cast_le.mpr r.stop) mx

end Ten.Burst
end

/-!
## Making all scalar choices for an accelerated trace step

The same height y can be used at every step of the block, as long as
the current length is at least n^y. The upper bound on the longer tuple
is dealt with by the log sum separately.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Burst

open Ten.Climb

variable {n t m b : ℕ} {x Y y θ δ M : ℝ}

theorem minLength (a : Band x Y θ δ b) (w : Rise.Room b δ (log (4*(n:ℝ))))
    (hn : 10 ≤ (n:ℝ)) (hy : x ≤ y) (ht : y*log (n:ℝ) ≤ log (t:ℝ)) :
    0 < t ∧ log (4*(n:ℝ))^22 ≤ (t:ℝ) ∧
      0.999995*log (t:ℝ) + δ * log (4*(n:ℝ)) ≤ log (t:ℝ) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hL := log_pos (by linarith : 1 < (n:ℝ))
  have h4 : log (4*(n:ℝ)) ≤ 2*log (n:ℝ) := by
    rw [log_mul (by norm_num) hp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ) < 4) (by linarith : (4:ℝ) ≤ n)]
  have hd := a.pos
  have hh := mul_le_mul_of_nonneg_right (a.small.trans hy) hL.le
  have q := mul_le_mul_of_nonneg_left h4 hd.le
  have ht' := (mul_pos (a.left.trans_le hy) hL).trans_le ht
  have tp : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,Nat.cast_zero,log_zero] at ht'
    exact lt_irrefl _ ht'
  exact ⟨tp,w.length (by positivity) (by linarith only [q,hh,ht,mul_pos hd hL]),
    by linarith only [q,hh,ht,mul_pos hd hL]⟩

theorem makeStep (a : Band x Y θ δ b) (w : Rise.Room b δ (log (4*(n:ℝ))))
    (hn : 10 ≤ (n:ℝ)) (hm : 0 < m) (mb : m ≤ b) (hM : 1 ≤ M)
    (hy : x ≤ y) (hy' : y ≤ Y) (ht : y*log (n:ℝ) ≤ log (t:ℝ))
    (r : Rounded t (rate θ m y) δ)
    (space : 2*longer t (rate θ m y) ≤ n)
    (maxCost : M + (longer t (rate θ m y):ℝ) ≤ (n:ℝ)^θ) :
    ∃ v : Window n m t (newLength t (rate θ m y)) M,
      t+v.j = longer t (rate θ m y) ∧ 200000 ≤ v.j := by
  let p := rate θ m y
  let l := longer t p
  let j := l - t
  let h := (t+j)/(m+1)
  have theta : 0 < θ := by linarith only [a.low]
  have yPos := a.left.trans_le hy
  obtain ⟨tp,tall,gap⟩ := minLength a w hn hy ht
  have e : t+j = l := Nat.add_sub_of_le (r.start.trans r.stop)
  have top : (↑(t+j:ℕ):ℝ)*(1-0.99999*p) ≤ (t:ℝ) := by rw [e];exact r.top
  have strong := manyLetters a w mb (hy.trans hy') (Rise.largeT w.one tall)
  have pp : 0 < p := by unfold p rate;positivity
  have inc := upperInc top
  have costs := control theta yPos.le inc strong
  have maxc : M + (↑(t+j:ℕ):ℝ) ≤ (n:ℝ)^θ := by rw [e];exact maxCost
  have mg := grow (by linarith only [hn]) hM maxc costs ht
  obtain ⟨cap,time⟩ := fit pp.le (a.top hy') inc
  have fit' : (m+1)*h ≤ t+j := Nat.mul_div_le _ _
  have nj : 200000 ≤ j := r.extra
  have extra : 0 < j := by omega
  have start : t ≤ newLength t p := r.start
  have stop : newLength t p ≤ t+j := by rw [e];exact r.stop
  have speed := (Nat.mul_le_mul_left m
    (show newLength t p - t ≤ j by omega)).trans time
  have unit : 1 ≤ exp (0.999995 * log (t:ℝ)) := by
    apply one_le_exp
    have h := log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast tp)
    positivity
  refine ⟨Rise.makeWindow (smallerRoom w hm mb) rfl tall fit' cap extra
    (by rw [e];exact space) start stop speed unit mg ?_ ?_,e,nj⟩
  · rw [log_exp];exact gap
  · rw [e];exact r.sep

end Ten.Burst
end

/-!
## All the scalar hypotheses at once

For fixed endpoints and fixed powers the same degree threshold works
for every initial tuple length in the interval. No probability law has
yet been chosen.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Burst

open Ten.Climb

def Covered (n m t v : ℕ) (β T : ℝ) :=
  ∃ w : Window (Fintype.card (Fin n)) m t v ((n:ℝ)^(β+0.00002)),
    2 * n.descFactorial (t+w.j) * (n:ℝ)^(-T) +
      12*((n:ℝ)^2+1)*((n:ℝ)^β)^w.j ≤ ((n:ℝ)^(β+0.00002))^w.j

structure Schedule (n m k s : ℕ) (β G y Y : ℝ) : Prop where
  lo : (s:ℝ)*exp (tally (β+0.00003) 0.99997 y m k) ≤
    (lengths (β+0.00003) y m s k:ℝ)
  hi : (lengths (β+0.00003) y m s k:ℝ) ≤
    (s:ℝ)*exp (tally (β+0.00003) 0.99999 Y m k)
  windows : ∀ i < k, Covered n (m+i) (lengths (β+0.00003) y m s i)
    (lengths (β+0.00003) y m s (i+1)) β (G*s)

theorem schedule {m k : ℕ} (hm : 0 < m) {x Y β G : ℝ}
    (hx : 0 < x) (hy : Y ≤ 1/4) (hb : 1/2 ≤ β) (ht : β+0.00003 ≤ 1)
    (hg : exp (tally (β+0.00003) 0.99999 Y m k) ≤ G) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : ℕ) (y : ℝ), x ≤ y → y ≤ Y →
      (n:ℝ)^y = (s:ℝ) → Schedule n m k s β G y Y := by
  let θ := β+0.00003
  obtain ⟨δ,a⟩ := chooseBand hx hy (show 1/2 ≤ θ by unfold θ;linarith) ht (m+k)
  filter_upwards [Rise.eventualRoom (show 0 < m+k by omega) a.pos,
    enoughSpace hy hb G,eventually_ge_atTop 10] with n w room hn
  have hn' : 10 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 1 ≤ (n:ℝ) := by linarith
  have gn := (exp_pos _).trans_le hg
  have hM : 1 ≤ (n:ℝ)^(β+0.00002) := one_le_rpow np (by linarith)
  intro s y h h' size
  have sp : 0 < (s:ℝ) := by rw [← size];positivity
  have hs : y * log (n:ℝ) ≤ log (s:ℝ) := by rw [← size,log_rpow (by positivity)]
  obtain ⟨_,big,_⟩ := minLength a w hn' h hs
  have many := marginLetters w (Rise.largeT w.one big)
  have r := route a h h' many (le_refl (m+k))
  refine ⟨r.finish,r.cap,?_⟩
  intro i hi
  have hl : (longSlot θ y m s i:ℝ) ≤ G*s := by
    rw [mul_comm G]
    exact (r.over i hi).trans (mul_le_mul_of_nonneg_left hg sp.le)
  have hs' : (s:ℝ) ≤ (n:ℝ)^Y := by rw [← size];exact rpow_le_rpow_of_exponent_le np h'
  obtain ⟨space,cost⟩ := room _ (hl.trans (mul_le_mul_of_nonneg_left hs' gn.le))
  have start := hs.trans (log_le_log sp (Nat.cast_le.mpr (r.least i hi.le)))
  obtain ⟨z,e,j⟩ := makeStep a w hn' (by omega) (by omega) hM h h' start
    (r.round i hi) space cost
  unfold Covered
  rw [Fintype.card_fin]
  refine ⟨z,fee hn' (by linarith only [hb]) ?_ j⟩
  rw [e]
  exact hl

end Ten.Burst
end

#print axioms Ten.Burst.route
#print axioms Ten.Burst.minLength
#print axioms Ten.Burst.makeStep
#print axioms Ten.Burst.schedule
