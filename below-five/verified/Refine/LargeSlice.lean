import Refine.LowerMarkers
import Ten.UniformReload
import Formation.Step32

/-!
# A large centralizer coset buys a step in volume

The training uses right cosets. Sending x to x a⁻¹ gives the left-coset
convention of the marker estimate, at twice the radius.
-/
noncomputable section
open Real Filter Equiv Finset
open scoped Classical
namespace Six.EarlyProgress
open Ten.Three Ten.Markers Ten.Centres Ten.Reload
open Six.RouteCoset
variable {n : ℕ} {G : Type*} [Group G] [DecidableEq G] {S : Finset G}
    {w : G} {d : Ten.Law.Gauge G} {R U : ℝ}

theorem fromSlice (pos : 1 < (n:ℝ)) (hu : 0 < U)
    (inside : ∀ a ∈ S, d.dist a ≤ R) (has : S.Nonempty)
    (many : 0.00001*U < C w S) :
    ∃ B : Finset G, (∀ a ∈ B, d.dist a ≤ 2*R) ∧
      Thick B (central w) ((n:ℝ)^(1e-6*(U/log n))) := by
  obtain ⟨a,ha,sz⟩ := maxSlice_attained w has
  have lower : (n:ℝ)^(1e-6*(U/log n)) < (↑(slice w S a).card : ℝ) := by
    rw [← sz,← log_lt_log_iff (by positivity) (Nat.cast_pos.mpr (maxSlice_pos w has)),
      log_rpow (zero_lt_one.trans pos),mul_assoc,div_mul_cancel₀ _ (log_pos pos).ne']
    unfold C at many
    linarith only [hu,many]
  let B := (slice w S a).image fun x => x * a⁻¹
  refine ⟨B,?_,1,B,?_,?_⟩
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    apply (d.triangle _ _).trans
    rw [d.rev,two_mul]
    exact add_le_add (inside _ (mem_slice.mp hx).1) (inside _ ha)
  · unfold B
    rw [card_image_of_injective _ (mul_left_injective _)]
    exact lower
  intro g hg
  refine ⟨?_,by rw [one_mul]; exact hg⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
  apply Subgroup.mem_centralizer_iff.mpr
  intro y hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact (mem_slice.mp hx).2.eq.symm

def Buy (n : ℕ) :=
  ∀ {L : Subgroup (Perm (Fin n))} {d : Ten.Law.Gauge L} {g : L} {σ : Ten.Law L}
    {b : ℕ} {S : Finset L} {U r ω : ℝ},
    0 < b → b ≤ n → 0.5 ≤ ω → ω ≤ 0.56 →
    (∀ j, (Ten.Periods.count (Fin n) g j:ℝ) ≤ (n:ℝ)^(ω:ℝ)) →
    (n:ℝ)^(2*ω-0.999989:ℝ) ≤ U → 1 ≤ r →
    S.Nonempty → (∀ a ∈ S, d.dist a ≤ 10^40*r) →
    (∀ a, d.dist a ≤ 2*(2*(10^40*r)) → a ≠ 1 →
       (Ten.Involution.fixedCount (Fin n) a:ℝ) < (n:ℝ)^(0.85:ℝ)) →
    σ.inside d 1 → PairLower σ (Fin n) → Prescribes σ id (Fin n) →
    0.00001*U < C (g^b) S →
      ∃ V : Finset L, (n:ℝ)^(0.0000003:ℝ)*U ≤ log (V.card:ℝ) ∧
        ∀ a ∈ V, d.dist a ≤ (n:ℝ)^(0.00000065:ℝ)*r

theorem canBuy : ∀ᶠ n : ℕ in atTop, Buy n := by
  filter_upwards [Ten.Periods.earlyPowers,Ten.Markers.Early.orbitGain,
    polylog (by norm_num : (0:ℝ)<0.00000065) 1 1,
    largePower (by norm_num : (0:ℝ)<0.0000001) (16*10^40),eventually_gt_atTop 1]
    with n long gain l radius hn
  intro L d g σ b S U r ω bp top bot high thin gate hr has near fixed initial lower spread large
  have pos : 1 < (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans pos
  have hu := (rpow_pos_of_pos np _).trans_le gate
  obtain ⟨B,close,big⟩ := fromSlice pos hu near has large
  have height : (n:ℝ)^(2*ω-0.9999905:ℝ) ≤ U/log n := by
    rw [le_div_iff₀ (log_pos pos)]
    apply le_trans _ gate
    rw [one_mul,pow_one] at l
    apply (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (n:ℝ)^(2*ω-0.9999905:ℝ))).trans
    rw [← rpow_add np]
    exact rpow_le_rpow_of_exponent_le pos.le (by linarith)
  have bigger : 1 ≤ 2*(10^40*r) := by linarith only [hr]
  have support : σ.inside d (2*(10^40*r)) := fun x h => (initial x h).trans bigger
  obtain ⟨V,sz,vol⟩ := gain bot high height big (cyclicCase _)
    (long g bot thin b bp top) fixed (zero_le_one.trans bigger) close
    support lower spread
  refine ⟨V,?_,?_⟩
  · have lsz := log_le_log (by positivity) sz
    rw [log_rpow np,mul_right_comm,div_mul_cancel₀ _ (log_pos pos).ne',mul_comm] at lsz
    exact lsz
  intro a ha
  apply (vol a ha).trans
  rw [show (0.00000065:ℝ)=0.0000001+0.00000055 by norm_num,rpow_add np]
  convert mul_le_mul_of_nonneg_right radius
    (mul_nonneg (rpow_pos_of_pos np (0.00000055:ℝ)).le (zero_le_one.trans hr)) using 1 <;> ring

end Six.EarlyProgress
end

#print axioms Six.EarlyProgress.fromSlice
#print axioms Six.EarlyProgress.canBuy
