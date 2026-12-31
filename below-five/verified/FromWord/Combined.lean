import FromWord.TrainingVector
import FromWord.Closing

/-!
# The improved diameter bound from a short word of large order
-/
open Real Filter Finset Babai.Alt Vtlean.NonVN Diameter250
open Ten.Test Ten.Passage.Chain
open scoped Classical
noncomputable section
open Six
namespace FromSeed
variable {β : ℝ} {n k : ℕ} {g : A n} {ξ : SumSpace (A n) k} {μ : Law (A n)}

theorem withGauge :
    ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ} {ξ : SumSpace (A n) k} {g : A n} {β : ℝ}
      (hn : Room n), Ten.Passage.Chain.Short.AtPrice β (combined (A n) k) ξ g →
        ∃ ω, WordProgress.Access β (tuple β ξ) (OnAlt.ordinary hn (generateAll n)) g ω := by
  filter_upwards [EarlyProgress.canBuy,
    Ten.Reload.largePower (by norm_num : (0:ℝ) < 0.00000065) 3,
    Ten.Start.tests] with n buy big tests
  intro k ξ g β hn h
  obtain ⟨ω,lo,hi,thin,credit⟩ := h.deposit
  have read (a : A n) (r : ℝ) (hr : 1 ≤ r) :
      a ∈ WalkBuild.ball (tuple β ξ) (OnAlt.ordinary hn (generateAll n)) r ↔
        (motion (scaled β ξ)).dist a ≤ r := by
    refine ⟨readLength,fun near => ?_⟩
    apply (WalkStabiliser.mem_ball (WalkState.metric (tuple β ξ)
      (OnAlt.ordinary hn (generateAll n)))).mpr
    change max (TraceFinal.D (tuple β ξ) a)
        (√(OnAlt.length univ a / (n:ℝ)^(1.626:ℝ))) ≤ r
    rw [exactMotion]
    apply max_le near
    apply le_trans _ hr
    refine sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
    rw [one_pow,div_le_iff₀ (rpow_pos_of_pos hn.pos _),one_mul]
    exact (OnAlt.length_iff (generateAll n) (by positivity)).mpr
      (allLetters hn (by norm_num) a)
  refine ⟨ω,?_,lo,hi,?_,buy,big,thin,?_,?_⟩
  · refine ⟨h.bank.1,h.bank.2.1,h.bank.2.2.trans (max_le_max le_rfl ?_)⟩
    let B := Ten.Centres.zone (combined (A n) k) ξ ((n:ℝ)^(1.0005+β:ℝ))
    have has : (1:A n) ∈ B := by
      apply inZone
      rw [Ten.Law.Gauge.unit]
      positivity
    apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨1,has⟩))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    apply (read a _ le_rfl).mpr
    rw [readMotion,div_le_iff₀ (rpow_pos_of_pos hn.pos _),one_mul]
    exact (mem_filter.mp ha).2
  · refine credit.trans (max_le_max le_rfl ?_)
    let B := Ten.Centres.zone (combined (A n) k) ξ ((n:ℝ)^(1.0005+β+2.735*(2*ω-1):ℝ))
    have has : (1:A n) ∈ B := by
      apply inZone
      rw [Ten.Law.Gauge.unit]
      positivity
    apply log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨1,has⟩))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    apply (read a _ (one_le_rpow hn.one.le (by linarith only [lo]))).mpr
    rw [readMotion,div_le_iff₀ (rpow_pos_of_pos hn.pos _),mul_comm,← rpow_add hn.pos]
    exact (mem_filter.mp ha).2
  · intro a
    rw [← Ten.Passage.Reduce.fixedCard]
    have eq := sameFixed a
    unfold Ten.Passage.Reduce.F at eq
    exact_mod_cast eq.symm
  obtain ⟨p,ready⟩ := h.ready
  obtain ⟨_,_,lower,pre⟩ := tests ready
  refine ⟨motion (scaled β ξ),read,p,?_,lower,pre⟩
  · intro a ha
    rw [readMotion,div_le_iff₀ (rpow_pos_of_pos hn.pos _),one_mul]
    exact (ready.2.1 a ha).trans (rpow_le_rpow_of_exponent_le hn.one.le (by linarith))

theorem smallPowers (hn : Room n) (h : Ten.Passage.Chain.Short.AtPrice β (combined (A n) k) ξ g) :
    Six.FromWord.PowerBudget (tuple β ξ) (OnAlt.ordinary hn (generateAll n)) g := by
  intro q v start sel i _ hi
  have root : (1000 : ℝ) ≤ √(log n) :=
    Real.le_sqrt_of_sq_le (by linarith only [hn.long])
  have huge : (10 : ℝ)^90 ≤ exp (√(log n)) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_exp, Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10), root]
  have hr : 1 ≤ q.r/10^80 := by
    rw [le_div_iff₀ (by positivity)]
    exact (by norm_num : (1:ℝ)*10^80 ≤ 10^90).trans (huge.trans ((le_log_iff_exp_le q.hr).mp start))
  let a : ℝ := (v.delta:ℝ)/100
  have price : (10000:ℝ)*(n:ℝ)^(a-0.90) ≤ q.r/10^80 := by
    rw [le_div_iff₀ (by positivity),mul_right_comm]
    exact (mul_le_mul_of_nonneg_right
      ((by norm_num : (10000:ℝ)*10^80 ≤ 10^90).trans huge)
      (rpow_pos_of_pos hn.pos _).le).trans sel.2
  have hi' : (i:ℝ) ≤ 10000*(n:ℝ)^a := by
    apply le_trans (Nat.cast_le.mpr hi)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (rpow_pos_of_pos hn.pos _).le) (by norm_num)
  change max (TraceFinal.D (tuple β ξ) (g^i))
      (√(OnAlt.length univ (g^i) / (n:ℝ)^(1.626:ℝ))) ≤ q.r/10^80
  rw [exactMotion]
  apply max_le
  · apply le_trans _ price
    rw [readMotion,div_le_iff₀ (rpow_pos_of_pos hn.pos _)]
    apply le_trans (Ten.Centres.powGauge _ _ _)
    apply le_trans (mul_le_mul hi' h.short
      (show 0 ≤ (motion ξ).dist g from norm_nonneg _) (by positivity))
    rw [mul_assoc,mul_assoc,← rpow_add hn.pos,← rpow_add hn.pos]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn.one.le
      (by linarith only [h.bank.1])) (by positivity)
  · apply le_trans _ hr
    refine sqrt_le_iff.mpr ⟨zero_le_one,?_⟩
    rw [one_pow,div_le_iff₀ (rpow_pos_of_pos hn.pos _),one_mul]
    exact (OnAlt.length_iff (generateAll n) (by positivity)).mpr
      (allLetters hn (by norm_num) (g^i))

theorem trainingInput : TrainingInput := by
  filter_upwards [Diameter250.eventually_room,Training.eventually_samples,withGauge] with n hn samples armed
  intro k ξ g
  rintro ⟨β,bad⟩
  obtain ⟨V,seed⟩ := origin hn bad
  obtain ⟨ω,access⟩ := armed hn bad
  exact Six.FromWord.discharge hn samples (generateAll n) seed (canReadPowers bad) access
    (smallPowers hn bad) (logBound hn bad _) (free hn bad _)

open SimpleGraph

/-- An element of order strictly greater than the degree in a small
word ball for the original generators and inverses. -/
def HasLargeOrderWord (S : Set (A n)) :=
  ∃ w : List (A n), (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
    (w.length:ℝ) ≤ (n:ℝ)^(0.100:ℝ) ∧ n < orderOf w.prod

def ProvedFor (e : ℝ) :=
  ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (A n), Subgroup.closure S = ⊤ → HasLargeOrderWord S →
    ((mulCayley S).diam:ℝ) ≤ (C:ℝ)*(n:ℝ)^e ∧
    ∀ g : A n, ∃ w : List (A n), (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
      (w.length:ℝ) ≤ (C:ℝ)*(n:ℝ)^e ∧ w.prod = g

theorem allSizes {e : ℝ} (he : 0 ≤ e)
    (large : ∀ᶠ n : ℕ in atTop, ∀ S : Set (A n), Subgroup.closure S = ⊤ → HasLargeOrderWord S →
      ((mulCayley S).diam:ℝ) ≤ (n:ℝ)^e) : ProvedFor e := by
  obtain ⟨N,high⟩ := large.exists_forall_of_atTop
  let total (n : ℕ) := ∑ S : Set (A n), (mulCayley S).diam
  let C := (∑ n ∈ range N, total n)+1
  have c : (1:ℝ) ≤ C := by exact_mod_cast (Nat.succ_pos (∑ n ∈ range N, total n))
  refine ⟨C,fun n S gen has => ?_⟩
  have result : ((mulCayley S).diam:ℝ) ≤ (C:ℝ)*(n:ℝ)^e := by
    by_cases h : N ≤ n
    · exact (high n h S gen has).trans (le_mul_of_one_le_left (by positivity) c)
    rcases n.eq_zero_or_pos with eq|pos
    · subst n
      have z : (mulCayley S).diam = 0 := diam_eq_zero.mpr (Or.inr inferInstance)
      rw [z,Nat.cast_zero]
      positivity
    have u : (mulCayley S).diam ≤ total n :=
      single_le_sum (f:=fun T : Set (A n) => (mulCayley T).diam)
        (fun _ _ => Nat.zero_le _) (mem_univ S)
    have t : total n ≤ ∑ j ∈ range N, total j :=
      single_le_sum (f:=total) (fun _ _ => Nat.zero_le _) (mem_range.mpr (not_le.mp h))
    have d : (mulCayley S).diam ≤ C := (u.trans t).trans (Nat.le_succ _)
    exact (Nat.cast_le.mpr d).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (one_le_rpow (by exact_mod_cast (show 1 ≤ n from pos)) he))
  refine ⟨result,fun g => ?_⟩
  obtain ⟨w,ok,len,prod⟩ := shortWord gen g
  exact ⟨w,ok,(Nat.cast_le.mpr len).trans result,prod⟩


theorem diameter (growth : WordGrowth) : ProvedFor 4.798 := by
  apply allSizes (by norm_num)
  filter_upwards [Ten.Terminal.fromInput (c:=0.024) (ε:=0.0001) (by norm_num)
    (by norm_num) (by norm_num),eventually_gt_atTop 0,
    Ten.Passage.Chain.Short.isolate growth StartLaw.upgrade.{0},trainingInput]
    with n done hn step stop
  intro S gen has
  rw [show (4.798:ℝ)=(2*4.2979+1)/2+0.0001 by norm_num]
  refine done _ (by norm_num) S ?_
  intro k ξ small
  apply readBudget hn
  by_contra bad
  obtain ⟨w,letters,cost,long⟩ := has
  have near : (motion ξ).dist w.prod ≤ (n:ℝ)^(0.100:ℝ) := by
    apply wordsInside
    refine ⟨w,?_,cost,rfl⟩
    have inside (a : A n) (ha : a ∈ S) : a ∈ unitSet (motion ξ) := by
      rw [← Finset.mem_coe, unitSet_eq]
      exact small _ ha
    intro a ha
    rcases letters a ha with h|h
    · exact .inl (inside _ h)
    · exact .inr (inside _ h)
  exact stop k ξ w.prod (step (Ten.Terminal.genOfUnit gen small) long near bad)

end FromSeed
end

#print axioms FromSeed.withGauge
#print axioms FromSeed.smallPowers
#print axioms FromSeed.trainingInput
#print axioms FromSeed.diameter

theorem diameter_with_short_word_of_growth (growth : Ten.Passage.Chain.WordGrowth) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ S : Set (alternatingGroup (Fin n)),
      Subgroup.closure S = ⊤ →
      (∃ w : List (alternatingGroup (Fin n)), (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
        (w.length:ℝ) ≤ (n:ℝ)^(0.100:ℝ) ∧ n < orderOf w.prod) →
        ((SimpleGraph.mulCayley S).diam : ℝ) ≤ (C:ℝ) * (n:ℝ)^(4.798:ℝ) ∧
        ∀ g : alternatingGroup (Fin n), ∃ w : List (alternatingGroup (Fin n)),
          (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧
          (w.length:ℝ) ≤ (C:ℝ) * (n:ℝ)^(4.798:ℝ) ∧ w.prod = g :=
  FromSeed.diameter growth

#print axioms diameter_with_short_word_of_growth
