import Six.NestPass
import Six.RouteExitPower

/-!
# Conversion from routed words to the next tuple law

Paper line 1037. We take the uniform law on the whole ball, whose size
is bounded below by the injection constructed by the routing tree. The
support calculation uses the lazy convolution directly, with its gap 1/896.
-/

noncomputable section
open GroupDiameter Real Vtlean.NonVN Babai.Alt
open Six.RouteExitKernel Six.RouteExitKernel.PowerBase

namespace Six.NestConvert

variable {n t : ℕ} {S : Finset (A n)} {R : ℝ}

lemma ratio (hn : Large n) (ht : 1 ≤ t) :
    20 ≤ ((start n:ℝ)-1) * (log 2 / log n) ∧
    (t:ℝ)/(↑(2*t):ℝ) ≤ (n:ℝ)^(-(log 2/log n)) := by
  have l := hn.plus
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have lo : 1/2 ≤ log (2:ℝ) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ l]
    have h₁ : 0 ≤ (start n:ℝ) - 1 := by
      have : (1:ℝ) ≤ start n := Nat.one_le_cast.mpr (by have := hn.start_low; omega)
      linarith
    nlinarith only [mul_le_mul_of_nonneg_left lo h₁, start_sq n, hn.L]
  · rw [Real.rpow_neg hn.pos.le, Real.rpow_def_of_pos hn.pos, mul_div_cancel₀ _ l.ne',
      exp_log (by norm_num)]
    push_cast
    exact le_of_eq (by field_simp)

lemma matching (hn : Large n) (ht : 1 ≤ t) :
    (n:ℝ) ^ (2*t) * (1 / (((n:ℝ)/2) ^ (4*t))) ≤ 1/6 := by
  have hp := hn.pos
  have h : 10000 ≤ (n:ℝ) := by exact_mod_cast hn.size
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num),one_mul,
    pow_mul, pow_mul]
  have fee : (n:ℝ)^2 * 6 ≤ ((n:ℝ) / 2)^4 := by
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) h 2) (sq_nonneg (n:ℝ)), sq_nonneg (n:ℝ)]
  calc
    _ ≤ ((n:ℝ)^2)^t * 6^t := mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) fee _

lemma one_step {b : Law (A n)} {μ : Babai.Law (ball S R)}
    (hr : 0 ≤ R) (sb : b.support ⊆ ball S R) :
    (W₁ b (JointWords.words μ)).support ⊆ ball S (2*R) := by
  classical
  have h : (conv b (JointWords.words μ)).support ⊆ ball S (2*R) := by
    intro g hg
    obtain ⟨x,hx,h⟩ := Law.mem_support_bind.mp hg
    obtain ⟨y,hy,rfl⟩ := Law.mem_support_map.mp h
    have mem : y ∈ ball S R := by
      by_contra miss
      rw [Law.mem_support,JointWords.words,Law.mass_ofFinset,ite_eq_right miss] at hy
      exact hy rfl
    rw [two_mul]
    exact mem_ball_mul hr hr (sb hx) mem
  refine BuildWalk.half_support ?_ (BuildWalk.half_support h ?_)
  · simp
  · intro g hg
    obtain ⟨x,hx,rfl⟩ := Law.mem_support_map.mp hg
    exact mem_ball_inv (h hx)

lemma steps {ζ : Law (A n)} (hr : 0 ≤ R)
    (supp : ζ.support ⊆ ball S R) (j : ℕ) :
    (ζ^j).support ⊆ ball S ((j:ℝ)*R) := by
  rw [← Six.RouteExit.steps_eq_pow]
  induction j with
  | zero => simp [walk]
  | succ j ih =>
    rw [walk,conv]
    intro g hg
    obtain ⟨a,ha,h⟩ := Law.mem_support_bind.mp hg
    obtain ⟨b,hb,rfl⟩ := Law.mem_support_map.mp h
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact mem_ball_mul hr (by positivity) (supp ha) (ih hb)

theorem convert (hn : Large n) (gen : Subgroup.closure (S : Set (A n)) = ⊤) :
    Six.NestPass.Convert S := by
  classical
  intro t R hr lev ht space many
  by_cases small : diam S ≤ (n:ℝ)^4 * (2*R)
  · exact Or.inl small
  right
  have h0 := zero_le_one.trans hr
  have hp := hn.pos
  have hl := hn.plus
  have hk := hn.start_low
  have ht' : 1 ≤ t := by omega
  let b := unifOn (ball S R) ⟨1, one_ball _ _⟩
  have sb : b.support ⊆ ball S R := (support_unifOn (ball S R) ⟨1,one_ball _ _⟩).subset
  have atom (g : A n) : b.mass g ≤ 1 / (((n:ℝ)/2) ^ (4*t)) := by
    unfold b
    erw [mass_unifOn]
    split
    · exact one_div_le_one_div_of_le (by positivity) many
    · positivity
  have moving : ∀ g ∈ b.support, ∀ h ∈ b.support, g ≠ h →
      (n:ℝ)/5 ≤ ((h⁻¹*g).val.support.card:ℝ) := by
    intro g hg h hh diff
    have mem := mem_ball_mul h0 h0 (mem_ball_inv (sb hh)) (sb hg)
    rw [← two_mul] at mem
    have enough : n < 4 * (h⁻¹*g).val.support.card := by
      by_contra! fail
      exact small (Diameter250.Faster.small_four hn gen (by linarith)
        ((lev.restrict (by omega : 3 ≤ start n)).radius (by linarith)) mem
        (fun e => diff (inv_mul_eq_one.mp e).symm) fail)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<5),mul_comm]
    exact_mod_cast (show n ≤ 5*(h⁻¹*g).val.support.card by omega)
  obtain ⟨kn,μ,mix⟩ := lev
  obtain ⟨price,rat⟩ := ratio hn ht'
  have gap := WeightedGap.gap (by have := hn.size; omega : 672 ≤ n)
    (by omega : 2 ≤ start n) kn ht (by omega : t < 2*t) (by omega) (matching hn ht')
    atom moving price rat mix
  let j := ⌈10000*(t:ℝ)*log n⌉₊
  have budget : 11*(t:ℝ)*log n ≤ (j:ℝ)*(1/896) := by
    have lo : 10000*(t:ℝ)*log n ≤ (j:ℝ) := Nat.le_ceil _
    linarith only [lo, Nat.cast_nonneg (α := ℝ) j]
  have next := Six.RouteExit.power_mixes (by omega : 1 ≤ n) (by omega : t ≤ n) gap budget
  refine ⟨by omega, _, next.enlarge ?_⟩
  apply (steps (by positivity : 0 ≤ 2*R) (one_step (μ:=μ) h0 sb) j).trans
  apply ball_mono
  have high : (j:ℝ) ≤ 10000*(t:ℝ)*log n + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10000*(t:ℝ)*log n)).le
  have lower : 1 ≤ (t:ℝ)*log n :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr ht') (by linarith [hn.L])
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [high,lower]) h0

open Six.NestPass

/-- The fixed-letter exit with all law conversions discharged. -/
theorem separation (h : Size n) (gen : Subgroup.closure (S : Set (A n)) = ⊤)
    (hr : 1 ≤ R) (opening : Level S R (start n))
    (last : Last S ((n:ℝ)^(0.481:ℝ) * R))
    (needed : Needed S ((n:ℝ)^(0.481:ℝ) * R))
    {a : A n} (ha : a ∈ ball S R) (hne : a ≠ 1)
    (hf : (n:ℝ)^(0.52:ℝ) ≤ ((fixed a).card:ℝ)) :
    diam S ≤ R * (n:ℝ)^(4.65:ℝ) :=
  Six.NestPass.separation h gen hr opening (convert h.large gen) last needed ha hne hf

end Six.NestConvert
