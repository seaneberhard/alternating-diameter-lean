import Refine.Count
import Refine.Symmetry

/-!
# The list estimate with a single bound for all the centralizer cosets
-/

noncomputable section
open Finset Real Six.WalkStabiliser Six.TraceShort Six.RouteCoset
open scoped Classical RealInnerProductSpace
namespace Six.Centred
variable {G V X : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq X] [MulAction G X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : Metric G V) {r R : ℝ}

omit [DecidableEq G] in
theorem oriented (x : X) (η : V) {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (eq : ‖η-m.z‖^2 = (1-b)*r^2) (hr : 0 < r) :
    (halfBall m η r).card ≤ 500*(tight m x η b r 0).card *
      ((halfBall m η r).image (fun g => g • x)).card := by
  refine card_le_mul_card_image (f := fun g => g • x) _ _ ?_
  intro y hy
  let A := (halfBall m η r).filter fun g => g • x = y
  have hne : A.Nonempty := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
    exact ⟨g,mem_filter.mpr ⟨hg,rfl⟩⟩
  let _ : Nonempty A := hne.to_subtype
  let v : A → V := fun g => m.ρ g.val η - target m.z η
  let s := 4/3*r^2 + 16/9*‖η-m.z‖^2
  have sp : 0 < s := by unfold s;positivity
  have inB (g : A) : len m g.val ≤ r :=
    (mem_ball _).mp (mem_filter.mp (mem_filter.mp g.property).1).1
  have hv (g : A) : ‖v g‖ ≤ √s :=
    le_sqrt_of_sq_le (mem_filter.mp (mem_filter.mp g.property).1).2
  obtain ⟨g,hg⟩ := TracePair.many_from_one v (by norm_num : (0:ℝ)<1.416)
    (sqrt_pos.mpr sp) hv
  let S := univ.filter fun h : A => ‖v g - v h‖ ≤ 1.416 * √s
  have count : A.card ≤ 500*S.card := by
    rw [Fintype.card_coe] at hg
    have low : (1:ℝ)/500*A.card ≤ S.card :=
      (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/500 ≤ 1-2/1.416^2)
        (Nat.cast_nonneg _)).trans hg
    rw [one_div,inv_mul_le_iff₀ (by norm_num : (0:ℝ)<500)] at low
    exact_mod_cast low
  have c : 1.416*√s ≤ √(F 0 b)*r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt sp.le,mul_pow,sq_sqrt (pos _ hb₁).le]
    unfold F s
    rw [eq,pow_zero]
    linarith only [mul_nonneg hb₀ (sq_nonneg r),sq_nonneg r]
  refine count.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
    (fun h : A => g.val⁻¹ * h.val) ?_ (fun _ _ _ _ e => Subtype.ext (mul_left_cancel e))))
  intro h hh
  have cost : m.L (g.val⁻¹*h.val)/m.R ≤ F 0 1*r^2 := by
    have rev : len m g.val⁻¹ = len m g.val := TraceQuotients.ell_inv _ _ _ m.inv _
    have short := len_mul m (rev.trans_le (inB g)) (inB h)
    have ub := (sqrt_le_iff.mp (max_le_iff.mp short).2).2
    unfold F
    rw [pow_zero]
    linarith only [ub,sq_nonneg r]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_ball _).mpr (max_le ?_ ?_),cost⟩,?_⟩
  · change ‖m.ρ (g.val⁻¹*h.val) η - η‖ ≤ _
    rw [TraceQuotients.quotient_norm]
    have w : ‖m.ρ g.val η - m.ρ h.val η‖ ≤ 1.416 * √s := by
      simpa only [v,sub_sub_sub_cancel_right] using (mem_filter.mp hh).2
    exact w.trans c
  · change √(m.L (g.val⁻¹*h.val)/m.R) ≤ _
    rw [sqrt_le_iff,mul_pow,sq_sqrt (pos _ hb₁).le]
    exact ⟨by positivity,cost.trans (mul_le_mul_of_nonneg_right (dom _ hb₁) (sq_nonneg r))⟩
  · have eg : g.val • x = y := (mem_filter.mp g.property).2
    have eh : h.val • x = y := (mem_filter.mp h.property).2
    rw [mul_smul,eh,← eg,inv_smul_smul]

omit [DecidableEq G] in
theorem first (x : X) (η : V) {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (eq : ‖η-m.z‖^2 = (1-b)*r^2) (hr : 0 < r) :
    (ball m r).card ≤ 1000*(tight m x η b r 0).card * (orbit m x r).card := by
  have sub : (halfBall m η r).image (fun g => g • x) ⊆ orbit m x r :=
    image_mono (fun g : G => g • x) (show halfBall m η r ⊆ ball m r from filter_subset _ _)
  refine (half m η r).trans ((Nat.mul_le_mul_left _ (oriented m x η hb₀ hb₁ eq hr)).trans ?_)
  rw [← mul_assoc,← mul_assoc,show 2*500=1000 by decide]
  exact Nat.mul_le_mul_left _ (card_le_card sub)

theorem volume (x : X) (u w : G) (hr : 0 < r) {T : Finset X}
    (hT : T ⊆ orbit m x r) (hne : T.Nonempty) (d : ℕ)
    (hfix : ∀ y ∈ T, u ^ d • y = y)
    (small : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → len m (u ^ (j*d)) ≤ 0.00001*r)
    (N M : ℕ) (limit : (2.5*1.416^N+4)*r ≤ R)
    (lift : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → Lifts w (u ^ (j*d)) (ball m R) M) :
    (ball m r).card * T.card^N ≤ (ball m R).card *
      (1000*(maxSlice w (ball m R)*(10000*(10000*M)))^N) := by
  have reps : ∀ y ∈ T, ∃ g, g ∈ ball m r ∧ g • x = y :=
    fun y hy => mem_image.mp (hT hy)
  choose! Y hy using reps
  have near (y : X) (yt : y ∈ T) : ‖m.ρ (Y y)⁻¹ m.z - m.z‖ ≤ r := by
    have h : len m (Y y)⁻¹ = len m (Y y) := TraceQuotients.ell_inv _ _ _ m.inv _
    exact (max_le_iff.mp (h.trans_le ((mem_ball m).mp (hy y yt).1))).1
  obtain ⟨η,b,close,hb₀,hb₁,eq,avg⟩ := centre T hne (fun y => m.ρ (Y y)⁻¹ m.z) m.z hr near
  let m' := moved m η
  let H (i : ℕ) := tight m x η b r i
  let A := maxSlice w (ball m R)*(10000*(10000*M))
  have hi (i : ℕ) (le : i ≤ N) : (√(F i b)+4)*r ≤ R :=
    (mul_le_mul_of_nonneg_right (size hb₀ le) hr.le).trans limit
  have traj (i : ℕ) (le : i ≤ N) : (H 0).card*T.card^i ≤ (H i).card*A^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := step m x u w hr Y hy η close hb₀ hb₁ avg d hfix small i M (hi _ (by omega)) lift
      change (H i).card * T.card ≤ (H (i+1)).card * A at h
      rw [pow_succ,← mul_assoc,pow_succ]
      refine (Nat.mul_le_mul_right _ (ih (by omega))).trans ?_
      rw [mul_right_comm]
      exact (Nat.mul_le_mul_right _ h).trans_eq (by ac_rfl)
  let O := orbit m x r
  have source : (ball m r).card ≤ 1000 * (H 0).card * O.card := first m x η hb₀ hb₁ eq hr
  have last : (H N).card * O.card ≤ (ball m R).card := by
    have prod := disjoint m x (r:=r) (s:=R) (T:=O) (Subset.refl _)
    apply le_trans _ (prod.trans (card_le_card (filter_subset _ _)))
    refine Nat.mul_le_mul_right _ (card_le_card ?_)
    intro g hg
    have a := recenter_back m g η close ((mem_ball m').mp (mem_filter.mp (mem_filter.mp hg).1).1)
    refine mem_filter.mpr ⟨(mem_ball m).mpr (a.trans ?_),(mem_filter.mp hg).2⟩
    linarith only [hi N le_rfl,hr]
  calc
    _ ≤ 1000 * (H 0).card * O.card * T.card^N := Nat.mul_le_mul_right _ source
    _ = (H 0).card*T.card^N * (1000*O.card) := by ac_rfl
    _ ≤ (H N).card*A^N * (1000*O.card) := Nat.mul_le_mul_right _ (traj N le_rfl)
    _ = ((H N).card*O.card) * (1000*A^N) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ last

theorem charge {A B C D U M : ℝ} {N : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hM : 0 < M) (hN : 1 ≤ N)
    (cost : A * D^N ≤ B * (1000*(C*(10000*(10000*M)))^N))
    (volume : U = log A) (cos : log C ≤ 0.00001*U)
    (other : log 1000 + 2*log 10000 + log M ≤ 0.000002*U) :
    (N:ℝ)*(log D-0.000012*U) ≤ log B - U := by
  have h := log_le_log (by positivity) cost
  rw [log_mul hA.ne' (by positivity), log_pow, log_mul hB.ne' (by positivity),
    log_mul (by norm_num : (1000:ℝ) ≠ 0) (by positivity),log_pow,
    log_mul hC.ne' (by positivity),log_mul (by norm_num : (10000:ℝ) ≠ 0) (by positivity),
    log_mul (by norm_num : (10000:ℝ) ≠ 0) hM.ne',← volume] at h
  have ne : (1:ℝ) ≤ N := by exact_mod_cast hN
  linarith only [h, mul_le_mul_of_nonneg_left cos (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left other (Nat.cast_nonneg N),
    le_mul_of_one_le_left (log_nonneg (by norm_num : (1:ℝ) ≤ 1000)) ne]

theorem estimate (x : X) (u w : G) (hr : 0 < r) {T : Finset X} {U : ℝ}
    (hT : T ⊆ orbit m x r) (hne : T.Nonempty) (d : ℕ)
    (hfix : ∀ y ∈ T, u ^ d • y = y)
    (small : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → len m (u ^ (j*d)) ≤ 0.00001*r)
    {N M : ℕ} (hn : 1 ≤ N) (hm : 0 < M) (limit : (2.5*1.416^N+4)*r ≤ R)
    (lift : ∀ j : ℕ, 1 ≤ j → j ≤ 10000 → Lifts w (u ^ (j*d)) (ball m R) M)
    (start : U = log ((ball m r).card:ℝ))
    (cos : log (maxSlice w (ball m R) : ℝ) ≤ 0.00001*U)
    (other : log 1000 + 2*log 10000 + log (M:ℝ) ≤ 0.000002*U) :
    (N:ℝ)*(log (T.card:ℝ)-0.000012*U) ≤ log ((ball m R).card:ℝ) - U := by
  have non : (ball m R).Nonempty := ⟨1,ball_one m (le_trans (by positivity) limit)⟩
  have initial : (ball m r).Nonempty := ⟨1,ball_one m hr.le⟩
  refine charge (Nat.cast_pos.mpr (card_pos.mpr initial)) (Nat.cast_pos.mpr (card_pos.mpr non))
    (Nat.cast_pos.mpr (maxSlice_pos w non)) (Nat.cast_pos.mpr (card_pos.mpr hne))
    (Nat.cast_pos.mpr hm) hn ?_ start cos other
  exact_mod_cast volume m x u w hr hT hne d hfix small N M limit lift

end Six.Centred
end
#print axioms Six.Centred.volume
#print axioms Six.Centred.estimate
