import Reduction.ReadPlain
import Reduction.ReadLogRun

/-! §§3–4. Iterate the logarithmic advances in an arbitrary permutation
marking. Only the tuple action and the conversion need to change. In
particular we charge the original radius once even if conversion gives
the whole opening level. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain.LogRun
open Babai.Alt.Reading.LogRun hiding TransportStep iterate log_law first_law

variable {n k K : ℕ} {S : Finset (Perms n)} {r R C : ℝ}

/-- The short branch uses exactly the scalar factor in the logarithmic
budget. Pretransitivity is used only for the full permutation action.
The transporting words themselves lie in the given ball. -/
lemma cheap_at_level {t : ℕ} (hn : Large n) (hk : 2000 ≤ k) (hr : 1 ≤ r)
    (law : Level S r k) (more : k < t) (top : t ≤ start n)
    (reach : Reaches (ball S r) (Tuples n t)) :
    Level S ((n:ℝ)^40 * r) (start n) ∨
      Level S (log (n:ℝ)^15 * Cheap.boost n k * r) t := by
  have walk (x y : Tuples n t) : ∃ g ∈ ball S r, g • x = y := by
    obtain ⟨u,rfl⟩ := @MulAction.exists_smul_eq (Perms n) (Tuples n t) _
      (Equiv.Perm.isMultiplyPretransitive (Fin n) t) x y
    exact reach x u
  obtain ⟨_,μ,mix⟩ := law
  rcases mixed_cheap_law hn hk hr μ mix more top walk with done|short
  · exact .inl ⟨hn.room le_rfl,done⟩
  have lp := hn.plus
  have logpow : 15*log (log (n:ℝ)) = log (log (n:ℝ)^15) := by
    rw [Real.log_pow]
    norm_num
  rw [Real.exp_add, logpow, Real.exp_log (by positivity)] at short
  exact .inr ⟨hn.room top,short⟩

/-- The only local input from the pinning argument. It asks for
transport at the actual distance cutoff, never for the improved law.
The lower bound R may include both the opening radius and 2n times
the radius of the reserve ball. -/
def TransportStep (S : Finset (Perms n)) (R : ℝ) (K : ℕ) : Prop :=
  ∀ (k : ℕ) (r : ℝ), 1000000000 ≤ k → k < K → R ≤ r → Level S r k →
    10000 ≤ height n k → ((k + jump n K k : ℕ):ℝ) ≤ exp (height n k / 10) →
    Reaches (ball S (travel n k * r)) (Tuples n (k + jump n K k))

/-- Each full advance pays for itself out of the decrease in the reserve.
Either the last jump or the expensive conversion can occur only once. -/
theorem iterate {k : ℕ} {r : ℝ} (hn : Large n) (top : K ≤ start n) (hr : 1 ≤ R)
    (localStep : TransportStep S R K)
    (hk : 1000000000 ≤ k) (target : k ≤ K) (rr : R ≤ r) (lev : Level S r k) :
    Level S (exp (reserve n K k) * r) K := by
  have pos := zero_le_one.trans (hr.trans rr)
  rcases target.eq_or_lt with e|e
  · subst K
    have q := (price_one hn hk).trans (funds (K:=k) hn hk le_rfl).2
    exact lev.radius (le_mul_of_one_le_left pos q)
  obtain ⟨more,le,_⟩ := jump_bounds hn hk e
  have w := localStep k r hk e rr lev (tall hn hk) (jump_room hn hk e top)
  have advance := le_mul_of_one_le_left pos (travel_bounds hn hk).1
  rcases cheap_at_level hn (by omega : 2000 ≤ k) ((hr.trans rr).trans advance)
      (lev.radius advance) more (le.trans top) w with done|nextLaw
  · rw [←mul_assoc] at done
    exact (done.restrict top).radius
      (mul_le_mul_of_nonneg_right (funds hn hk target).1 pos)
  have up : Level S (price n k*r) (k + jump n K k) := by
    rw [price,mul_assoc _ (travel n k)]
    exact nextLaw
  rcases le.eq_or_lt with last|ongoing
  · rw [last] at up
    exact up.radius (mul_le_mul_of_nonneg_right (funds hn hk target).2 pos)
  have full : jump n K k = ⌊height n k⌋₊ := by
    unfold jump at ongoing ⊢
    omega
  have bigger := rr.trans (le_mul_of_one_le_left pos (price_one hn hk))
  have endLaw := iterate (k:=k + jump n K k) (r:=price n k*r)
    hn top hr localStep (hk.trans more.le) le bigger up
  rw [←mul_assoc,full] at endLaw
  exact endLaw.radius (mul_le_mul_of_nonneg_right (pay hn hk) pos)
termination_by K-k
decreasing_by omega

/-- Starting with the billion-letter law, the cost to reach ceil(C log n)
is a fixed polynomial in n.  The bound C ≤ (log n)^3 ensures that the
target never exceeds the opening level. -/
theorem log_law (hn : Large n) (hc : 1 ≤ C) (fit : C ≤ log (n:ℝ)^3)
    (hr : 1 ≤ R) (base : Level S R 1000000000)
    (localStep : TransportStep S R ⌈C*log (n:ℝ)⌉₊) :
    Level S ((n:ℝ)^(1000000000*(C+3)) * R) ⌈C*log (n:ℝ)⌉₊ := by
  let target := ⌈C*log (n:ℝ)⌉₊
  have lp := hn.plus
  have np := hn.pos
  have upper : target ≤ start n := by
    apply Nat.ceil_mono
    exact (mul_le_mul_of_nonneg_right fit lp.le).trans_eq (by ring)
  have lower : 1000000000 ≤ target := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_ofNat]
    exact (show 1000000000 ≤ log (n:ℝ) by linarith only [hn.log]).trans
      ((le_mul_of_one_le_left lp.le hc).trans (Nat.le_ceil _))
  have cp := zero_le_one.trans hc
  have cap : (target:ℝ) < C*log (n:ℝ)+1 := Nat.ceil_lt_add_one (mul_nonneg cp lp.le)
  have l := iterate hn upper hr localStep le_rfl lower le_rfl base
  apply l.radius
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hr)
  rw [←log_le_log_iff (exp_pos _) (by positivity),log_exp,log_rpow np]
  unfold reserve
  rw [Nat.cast_ofNat]
  linarith only [cap,hn.log,div_le_self lp.le (by norm_num : (1:ℝ) ≤ 1000000000)]

/-- The concrete target used to begin the involution stage. -/
theorem first_law (hn : Large n) (hr : 1 ≤ R) (base : Level S R 1000000000)
    (localStep : TransportStep S R (Boot.first n)) :
    Level S ((n:ℝ)^(1000000000*(10^26+3):ℝ) * R) (Boot.first n) := by
  have fit : (10:ℝ)^26 ≤ log (n:ℝ)^3 :=
    (by norm_num : (10:ℝ)^26 ≤ (10^20)^3).trans
      (pow_le_pow_left₀ (by norm_num) hn.log 3)
  exact log_law hn (by norm_num) fit hr base localStep

#print axioms log_law
#print axioms first_law

end Babai.Alt.Reading.Plain.LogRun
end
