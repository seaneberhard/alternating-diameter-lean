import Reduction.ReadPlainOpening

/-! Proposition 3.2 for an arbitrary real coefficient C ≥ 1.
Until the fixed logarithmic target, shorten the previously constructed
transport. Beyond it the initial volume bound pays for the 2t-letter
fixers in Lemma 2.6. Choosing them in the reserve ball keeps the
small-support alternative independent of the subsequent radii. -/

noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain.LogRun
open Babai.Alt.Reading.LogRun (height jump distance travel tall jump_bounds)

variable {n k t m : ℕ} {S : Finset (Perms n)} {r R C : ℝ}

/-- Restrict the tuple, leaving the transporting word unchanged. -/
private lemma shorter (fit : m ≤ n) (le : t ≤ m) (h : Reach S r m) :
    Reach S r t := by
  let p := MulActionHom.embMap (Perms n) (Fin n) (Fin.castLEEmb le)
  let z : Tuples n m := Fin.castLEEmb fit
  have tr : MulAction.IsPretransitive (Perms n) (Tuples n t) :=
    Equiv.Perm.isMultiplyPretransitive (Fin n) t
  intro x g
  obtain ⟨u,e⟩ := MulAction.exists_smul_eq (Perms n) (p z) x
  obtain ⟨w,hw,move⟩ := h (u • z) g
  refine ⟨w,hw,?_⟩
  have q := congrArg p move
  simpa only [p.map_smul,e] using q

/-- Even the first step crossing the fixed target starts far enough above
log n to apply Lemma 2.6 with u = 2t. -/
private lemma half_bound (hn : Large n) (hk : 1000000000 ≤ k)
    (high : Boot.first n < t) (twice : t ≤ 2*k) :
    ((t:ℝ)/((2*t:ℕ):ℝ))^(k-1) ≤ ((n:ℝ)^50)⁻¹ := by
  have tp : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have np := hn.pos
  have e : (t:ℝ)/((2*t:ℕ):ℝ) = 1/2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  rw [e, ← Real.log_le_log_iff (by positivity) (by positivity),
    log_pow, log_inv, log_pow, Nat.cast_ofNat]
  have sub : ((k - 1 : ℕ):ℝ) = (k:ℝ)-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have big : (10:ℝ)^26 * log (n:ℝ) ≤ 2*k := by
    have a := (Boot.first_stage hn).lower.trans (Nat.cast_le.mpr (high.le.trans twice))
    rwa [Nat.cast_mul,Nat.cast_ofNat] at a
  linarith only [big,sub,hn.L,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2))
      (Nat.cast_nonneg (α:=ℝ) (k - 1))]

private lemma travel_room (hn : Large n) (hk : 1000000000 ≤ k) (ht : t ≤ start n) :
    8*(t:ℝ) ≤ travel n k := by
  have lp := hn.plus
  have l1 : 1 ≤ log (n:ℝ) := by linarith only [hn.L]
  have a : (t:ℝ) ≤ log (n:ℝ)^5 := (Nat.cast_le.mpr ht).trans hn.start_le
  have b : log (n:ℝ)^6 ≤ (distance n k:ℝ) :=
    (pow_le_pow_right₀ l1 (by decide : 6 ≤ 110)).trans
      ((le_mul_of_one_le_left (by positivity)
        (one_le_exp_iff.mpr (show 0 ≤ 600*height n k by linarith only [tall hn hk]))).trans
          (Nat.le_ceil _))
  unfold travel
  linarith only [a,b,mul_le_mul_of_nonneg_right hn.L
    (show 0 ≤ log (n:ℝ)^5 by positivity),show 0 ≤ log (n:ℝ)^5 by positivity]

/-- Lemma 2.6 with the fixing words chosen at radius 2R and the relabelling
law at radius r. The words remain available throughout the iteration. -/
private lemma reserve_transport (hn : Large n) (hr : 1 ≤ R) (rr : 2*R ≤ r)
    (far : ∀ g ∈ ball S (2*R), g ≠ 1 → n < 4*(moved g).card)
    (hk : 1000000000 ≤ k) (law : Level S r k) (top : t ≤ start n)
    (high : Boot.first n < t) (twice : t ≤ 2*k)
    (bill : (2*t:ℕ)*log (n:ℝ) < volume S R) : Reach S (travel n k*r) t := by
  have hR := zero_le_one.trans hr
  have hp : 0 ≤ r := by linarith only [rr,hR]
  have hu : 2*t < n := by have := hn.spare; omega
  have ratio := half_bound hn hk high twice
  obtain ⟨room,μ,mix⟩ := law
  have supply (P : Finset (Fin n)) :
      ∃ g : Perms n, P.card = 2*t → g ∈ ball S (2*r) ∧ (∀ x ∈ P, g x = x) ∧
        n < 4*g.support.card := by
    by_cases e : P.card = 2*t
    · obtain ⟨g,hg,a,b⟩ := MixedTransport.nontrivial_fixer (by omega) hR e bill
      exact ⟨g, fun _ => ⟨ball_mono (by linarith only [rr,hp]) hg,b,far g hg a⟩⟩
    exact ⟨1,fun b => (e b).elim⟩
  choose h hh using supply
  have fixes : MixedTransport.Fixers S (2*r) (2*t) h :=
    ⟨fun P hP => (hh P hP).1,fun P hP => (hh P hP).2.1,fun P hP => (hh P hP).2.2⟩
  have all (j : ℕ) (hj : j < t) :
      MixedTransport.Ordinary S (2*r+2*r) j (((n:ℝ)^35)⁻¹) := by
    refine MixedTransport.ordinary_square hn.size hp (by omega) room μ mix fixes
      (by omega : j < 2*t) hu (le_trans ?_ ratio)
    gcongr
  have tiny : (t:ℝ)*((n:ℝ)^35)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (pow_pos hn.pos _)]
    exact (Nat.cast_lt.mpr (by omega : t < n)).trans_le (le_self_pow₀ hn.one.le (by decide))
  intro X g
  obtain ⟨z,hz⟩ := MixedTransport.good_prefix_target X all tiny
  obtain ⟨v,hv,ev⟩ := MixedTransport.route_prefixes X z hz (by positivity)
  obtain ⟨w,hw,ew⟩ := MixedTransport.route_prefixes (g • X) z hz (by positivity)
  refine ⟨w⁻¹*v,ball_mono (mul_le_mul_of_nonneg_right (travel_room hn hk top) hp) ?_,?_⟩
  · rw [show 8*(t:ℝ)*r = t*(2*r+2*r)+t*(2*r+2*r) by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv hw) hv
  rw [mul_smul,ev,←ew,inv_smul_smul]

/-- The pure transport hypothesis for the entire logarithmic run.
The support test refers only to the original reserve ball. -/
theorem transport_step (hn : Large n) (hc : 1 ≤ C)
    (top : ⌈C*log (n:ℝ)⌉₊ ≤ start n) (hr : 1 ≤ R)
    (rich : max ((10:ℝ)^60) (2*C+5) * log (n:ℝ)^2 ≤ volume S R)
    (far : ∀ g ∈ ball S (2*R), g ≠ 1 → n < 4*(moved g).card)
    (rad : 2*(n:ℝ)*R ≤ r) : TransportStep S r ⌈C*log (n:ℝ)⌉₊ := by
  let K := ⌈C*log (n:ℝ)⌉₊
  intro k v hk short rv law _ _
  let t := k + jump n K k
  have base := rad.trans rv
  obtain ⟨more,limit,ratio⟩ := jump_bounds hn hk short
  rcases le_or_gt t (Boot.first n) with low|high
  · have : NeZero n := ⟨by have := hn.size; omega⟩
    have first : k < Boot.first n := more.trans_le low
    have reserve : 10^60*log (n:ℝ)^2 ≤ volume S R :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans rich
    obtain ⟨_,μ,mix⟩ := law
    have a : Plain.Arena S R v k μ :=
      ⟨hn,Slot.height_ge n,by omega,first.le,reserve,hr,base,far,mix⟩
    refine shorter ?_ ?_ (next_transport a hk first)
    · have := (jump_bounds hn hk first).2.1.trans (Boot.first_stage hn).top
      have := hn.spare
      omega
    · change t ≤ _
      unfold t jump at low ⊢
      omega
  have rr : 2*R ≤ v := (mul_le_mul_of_nonneg_right
    (by linarith only [hn.one] : (2:ℝ) ≤ 2*n) (zero_le_one.trans hr)).trans base
  refine reserve_transport hn hr rr far hk law (limit.trans top) high (by omega) ?_
  have lp := hn.plus
  have tl : (t:ℝ) < C*log (n:ℝ)+1 :=
    (Nat.cast_le.mpr limit).trans_lt (Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hc) lp.le))
  have charge : (2*C+5)*log (n:ℝ)^2 ≤ volume S R :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans rich
  refine lt_of_lt_of_le ?_ charge
  change ((2*t:ℕ):ℝ)*log (n:ℝ) < _
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_lt_mul_of_pos_right tl lp,mul_le_mul_of_nonneg_right hn.L lp.le,lp]

/-- Proposition 3.2. The exceptional radius is n²¹ r, measured in the
given generators. Transport is at the printed radius 6Dr. -/
theorem proposition_3_2 (hn : Large n) (hc : 1 ≤ C)
    (top : ⌈C*log (n:ℝ)⌉₊ ≤ start n) (hr : 1 ≤ R)
    (rich : max ((10:ℝ)^60) (2*C+5) * log (n:ℝ)^2 ≤ volume S R)
    (rad : 2*(n:ℝ)*R ≤ r)
    (hk : 1000000000 ≤ k) (short : k < ⌈C*log (n:ℝ)⌉₊) (law : Level S r k) :
    (∀ x y : Tuples n (k + jump n ⌈C*log (n:ℝ)⌉₊ k),
      ∃ g ∈ ball S (travel n k*r), g • x = y) ∨
      ∀ g : A n, g.val ∈ ball S ((n:ℝ)^21*r) := by
  by_cases far : ∀ g ∈ ball S (2*R), g ≠ 1 → n < 4*(moved g).card
  · exact .inl (Reach.all (transport_step hn hc top hr rich far rad k r hk short le_rfl law
      (tall hn hk) (Reading.LogRun.jump_room hn hk short top)))
  push Not at far
  obtain ⟨w,hw,hne,small⟩ := far
  have rr : 2*R ≤ r := (mul_le_mul_of_nonneg_right
    (by linarith only [hn.one] : (2:ℝ) ≤ 2*n) (zero_le_one.trans hr)).trans rad
  obtain ⟨_,μ,mix⟩ := law.restrict (by omega : 3 ≤ k)
  exact .inr (Reading.small_finish hn.size (by linarith only [hr,rr]) μ mix
    (ball_mono rr hw) hne small)

#print axioms transport_step
#print axioms proposition_3_2

end Babai.Alt.Reading.Plain.LogRun
end
