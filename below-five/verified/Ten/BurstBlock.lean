import Ten.BurstSchedule
import Ten.TestedChain
import Ten.WindowBounds

/-!
# From one initial trace and one fixed-letter test to the next trace

This is the trace part of one block of Section 8. All the constants
are explicit. There is no input about intermediate powers of the law,
tuple lengths, or integer rounding.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Burst

open Ten.Involution Ten.Climb Ten.Twist Equiv

theorem accelerated {m k : ℕ} (hm : 0 < m) (many : 3*m ≤ k) {x Y β G : ℝ}
    (hx : 0 < x) (hy : Y ≤ 1/4) (hb : 1/2 ≤ β) (ht : β+0.00003 ≤ 1)
    (hg : exp (tally (β+0.00003) 0.99999 Y m k) ≤ G) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : ℕ) (y : ℝ), x ≤ y → y ≤ Y → (n:ℝ)^y = (s:ℝ) →
    ∀ {H : Subgroup (Perm (Fin n))} (p : Law H) (d : Law.Gauge H) {R : ℝ}, 0 ≤ R →
      cosetBound p.w ((n:ℝ)^(-(G*s))) → p.inside d R →
      (∀ u, d.dist u ≤ 2*((m+k:ℕ):ℝ)*R → u^2 ≠ 1 → (fixedCount (Fin n) u:ℝ) ≤ (n:ℝ)^β) →
      traceAt p.gram.w (fun u : H => u.val) s m ≤ 3 →
    ∃ v : ℕ, (s:ℝ)*exp (tally (β+0.00003) 0.99997 y m k) ≤ v ∧
      (v:ℝ) ≤ (s:ℝ)*exp (tally (β+0.00003) 0.99999 Y m k) ∧
      traceAt p.gram.w (fun u : H => u.val) v (m+k) ≤ 2 := by
  filter_upwards [schedule hm hx hy hb ht hg,eventually_ge_atTop 1] with n good hn
  intro s y h h' size H p d R hr cap near test init
  have ok := good s y h h' size
  let t := lengths (β+0.00003) y m s
  have M : 1 ≤ (n:ℝ)^(β+0.00002) :=
    one_le_rpow (by exact_mod_cast hn) (by linarith only [hb])
  let cert := fun (i : ℕ) (hi : i < k) => Classical.choose (ok.windows i hi)
  refine ⟨t k,ok.lo,ok.hi,?_⟩
  exact Law.tested_climb p d hn (by positivity) (by positivity) hr cap near hm many
    test t (fun _ => (n:ℝ)^(β+0.00002)) (fun _ _ => M) cert
    (fun i hi => Classical.choose_spec (ok.windows i hi)) init

end Ten.Burst
end

/-!
## From the finite log sum to growth of height

For a block started at height y between x and Y we use its lower sum
at x as a uniform price. The finite correction to log n in the last
inequality pays for the change from log length to log height.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Burst

open Finset

theorem logScale {x y a b : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (ha : a < 1) (hb : b < 1) (e : a*y = b*x) :
    y * (-log (1-a)) ≤ x * (-log (1-b)) := by
  have hp := sub_pos.mpr ha
  have hq := sub_pos.mpr hb
  have p := Rise.logLower zero_lt_one hp
  rw [log_one,sub_zero,sub_le_comm] at p
  have p' := (le_div_iff₀ hp).mp p
  have q := Rise.logLower hq hp
  rw [sub_le_comm] at q
  have q' := (le_div_iff₀ hp).mp q
  have r := mul_le_mul_of_nonneg_left p' (sub_nonneg.mpr h)
  have s := mul_le_mul_of_nonneg_left q' hx
  apply le_of_mul_le_mul_left _ hp
  linarith only [r,s,e]

variable {θ c x y Y δ : ℝ} {b s m k : ℕ}

theorem scaled (a : Band x Y θ δ b) (h : x ≤ y) (h' : y ≤ Y)
    (m k : ℕ) :
    y * tally θ 0.99997 x m k ≤ x * tally θ 0.99997 y m k := by
  rw [tally,tally,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  apply logScale a.left.le h
    (by linarith only [a.tight (m:=m+i) (h.trans h')])
    (by linarith only [a.tight (m:=m+i) h'])
  unfold rate
  ring

theorem tallyPos (a : Band x Y θ δ b) (h : x ≤ Y) (m : ℕ) (hk : 0 < k) :
    0 < tally θ 0.99997 x m k :=
  sum_pos (fun i _ => chargePos a le_rfl h (by norm_num) (by norm_num) m i)
    (nonempty_range_iff.mpr hk.ne')

theorem compareLogs {P Q L C : ℝ} (hL : 0 < L) (hC : 0 < C)
    (hp : 0 < P) (h : P*(L+C) ≤ Q*L) :
    C ≤ (L+C)*(log Q - log P) := by
  have hq : 0 < Q := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h) hL.le
  have hh := mul_le_mul_of_nonneg_left (Rise.logLower hp hq) (add_pos hL hC).le
  refine le_trans ?_ hh
  rw [mul_sub,mul_one,← mul_div_assoc,le_sub_comm,div_le_iff₀ hq]
  linarith only [h]

theorem stepPrice (a : Band x Y θ δ b) (h : x ≤ y) (h' : y ≤ Y) (hk : 0 < k)
    {n v : ℕ} (hn : 1 < (n:ℝ)) (size : (n:ℝ)^y = (s:ℝ))
    (lower : (s:ℝ)*exp (tally θ 0.99997 y m k) ≤ (v:ℝ)) :
    let C := tally θ 0.99997 x m k / x
    C ≤ (log (n:ℝ)+C)*(log (log (v:ℝ)) - log (log (s:ℝ))) := by
  have h0 := zero_lt_one.trans hn
  have sp : 0 < (s:ℝ) := by rw [← size];positivity
  have ls : log (s:ℝ) = y*log (n:ℝ) := by rw [← size,log_rpow h0]
  have hn' := log_pos hn
  have hp : 0 < log (s:ℝ) := ls.symm ▸ mul_pos (a.left.trans_le h) hn'
  have q := log_le_log (by positivity) lower
  rw [log_mul sp.ne' (by positivity),log_exp] at q
  have Cpos := div_pos (tallyPos a (h.trans h') m hk) a.left
  apply compareLogs hn' Cpos hp
  have rate' : y * (tally θ 0.99997 x m k / x) ≤ tally θ 0.99997 y m k := by
    rw [← mul_div_assoc,div_le_iff₀ a.left,mul_comm _ x]
    exact scaled a h h' _ _
  rw [ls] at q ⊢
  linarith only [mul_le_mul_of_nonneg_right q hn'.le,
    mul_le_mul_of_nonneg_right rate' hn'.le]

end Ten.Burst
end

/-!
## Accumulation of the radius factors in one height interval

If the radius is multiplied by F each time, d complete blocks cost F^d.
The bound holds up to any exit height u. One final crossing can always
be charged by one extra factor F.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Burst

variable {C L x u F : ℝ} {d n : ℕ}

theorem elapsed (P : ℕ → ℝ) (step : ∀ i < d, C ≤ (L+C)*(P (i+1) - P i)) :
    (d:ℝ) * C ≤ (L+C)*(P d - P 0) := by
  induction d with
  | zero => simp
  | succ j ih =>
    have prev := ih (fun i h => step i (by omega))
    rw [Nat.cast_succ]
    linarith only [prev,step j (by omega)]

theorem duration (hL : 0 < L) (hc : 0 < C) (hx : 0 < x) (t : ℕ → ℕ)
    (low : x*L ≤ log (t 0:ℝ)) (hq : 0 < log (t d:ℝ)) (high : log (t d:ℝ) ≤ u*L)
    (step : ∀ i < d, C ≤ (L+C)*(log (log (t (i+1):ℝ)) - log (log (t i:ℝ)))) :
    (d:ℝ)*C ≤ (L+C)*log (u/x) := by
  have h := elapsed (fun i => log (log (t i:ℝ))) step
  have hu := pos_of_mul_pos_left (hq.trans_le high) hL.le
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have f := sub_le_sub (log_le_log hq high) (log_le_log (mul_pos hx hL) low)
  rw [log_mul hu.ne' hL.ne',log_mul hx.ne' hL.ne'] at f
  rw [log_div hu.ne' hx.ne']
  linarith only [f]

theorem price (hn : 1 < (n:ℝ)) (hc : 0 < C) (hx : 0 < x)
    (hf : 1 ≤ F) (t : ℕ → ℕ)
    (low : x*log (n:ℝ) ≤ log (t 0:ℝ)) (hq : 0 < log (t d:ℝ)) (high : log (t d:ℝ) ≤ u*log (n:ℝ))
    (step : ∀ i < d, C ≤ (log (n:ℝ)+C)*(log (log (t (i+1):ℝ)) - log (log (t i:ℝ)))) :
    F^d ≤ F^(log (u/x)) * (n:ℝ)^((log F/C)*log (u/x)) := by
  have bound := duration (log_pos hn) hc hx t low hq high step
  have fp := zero_lt_one.trans_le hf
  have np := zero_lt_one.trans hn
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
    log_mul (by positivity) (by positivity),log_rpow fp,log_rpow np]
  have q := mul_le_mul_of_nonneg_right bound (log_nonneg hf)
  field_simp
  linarith only [q]

end Ten.Burst
end

/-!
## One accelerated block, including its price in logarithmic height

This combines the trace conclusion and the growth of the new length.
The upper bound is needed for later uses of delayed input laws.
-/

open Real Filter
open scoped Classical
noncomputable section
namespace Ten.Burst

open Ten.Involution Ten.Twist Equiv

theorem blockPrice {m k : ℕ} (hm : 0 < m) (many : 3*m ≤ k) {x Y β G : ℝ}
    (hx : 0 < x) (hy : Y ≤ 1/4) (hb : 1/2 ≤ β) (ht : β+0.00003 ≤ 1)
    (hg : exp (tally (β+0.00003) 0.99999 Y m k) ≤ G) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : ℕ), (n:ℝ)^x ≤ s → (s:ℝ) ≤ (n:ℝ)^Y →
    ∀ {H : Subgroup (Perm (Fin n))} (p : Law H) (d : Law.Gauge H) {R : ℝ}, 0 ≤ R →
      cosetBound p.w ((n:ℝ)^(-(G*s))) → p.inside d R →
      (∀ u, d.dist u ≤ 2*((m+k:ℕ):ℝ)*R → u^2 ≠ 1 → (fixedCount (Fin n) u:ℝ) ≤ (n:ℝ)^β) →
      traceAt p.gram.w (fun u : H => u.val) s m ≤ 3 →
    let C := tally (β+0.00003) 0.99997 x m k / x
    ∃ v : ℕ, s < v ∧ (v:ℝ) ≤ (s:ℝ)*exp (tally (β+0.00003) 0.99999 Y m k) ∧
      C ≤ (log (n:ℝ)+C)*(log (log (v:ℝ)) - log (log (s:ℝ))) ∧
      traceAt p.gram.w (fun u : H => u.val) v (m+k) ≤ 2 := by
  obtain ⟨δ,a⟩ := chooseBand hx hy (by linarith only [hb] : 1/2 ≤ β+0.00003) ht (m+k)
  filter_upwards [accelerated hm many hx hy hb ht hg,eventually_ge_atTop 2]
    with n ready hn
  intro s low high H p d R hr cap near test init
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have np := zero_lt_one.trans hn'
  have sp := lt_of_lt_of_le (by positivity : 0 < (n:ℝ)^x) low
  let y := log (s:ℝ) / log (n:ℝ)
  have hL := log_pos hn'
  have size : (n:ℝ)^y = (s:ℝ) := by
    rw [rpow_def_of_pos np]
    unfold y
    rw [mul_div_cancel₀ _ hL.ne',exp_log sp]
  have h : x ≤ y := (rpow_le_rpow_left_iff hn').mp (low.trans_eq size.symm)
  have h' : y ≤ Y := (rpow_le_rpow_left_iff hn').mp (size.trans_le high)
  obtain ⟨v,lo,hi,mix⟩ := ready s y h h' size p d hr cap near test init
  have hk : 0 < k := by omega
  have pos : 0 < tally (β+0.00003) 0.99997 y m k := Finset.sum_pos
    (fun i (_ : i ∈ Finset.range k) => chargePos a h h' (by norm_num : (0:ℝ) < 0.99997)
      (by norm_num) m i) (Finset.nonempty_range_iff.mpr hk.ne')
  have lt : (s:ℝ) < v :=
    (lt_mul_of_one_lt_right sp (one_lt_exp_iff.mpr pos)).trans_le lo
  exact ⟨v,by exact_mod_cast lt,hi,stepPrice a h h' hk hn' size lo,mix⟩

end Ten.Burst
end

#print axioms Ten.Burst.accelerated
#print axioms Ten.Burst.scaled
#print axioms Ten.Burst.stepPrice
#print axioms Ten.Burst.duration
#print axioms Ten.Burst.price
#print axioms Ten.Burst.blockPrice
