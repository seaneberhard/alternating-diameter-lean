import Six.CostRoute
import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semiring

/-!
The four displacement estimates of paper.tex lines 2419–2458. Every subtree can
stop early. At a split the left and right children have the same depth budget,
but only the right child spends a right turn. The conditioning factor is paid
only on the left. The last theorem takes the certified parameters of lines
3249–3256 directly.
-/

namespace Six.RouteWeights

open Real

/-- The same endpoint estimates S and A use the same left route twice. -/
structure Costs where
  S : ℝ
  H : ℝ
  T : ℝ
  A : ℝ

/-- The four inequalities at a split, lines 2440–2443. -/
structure Join (κ : ℝ) (l r c : Costs) : Prop where
  S : c.S ≤ √(2 * κ) * l.S + r.A
  H : c.H ≤ √κ * (l.H + l.S) + r.T
  T : c.T ≤ 2 * √κ * l.H + r.T
  A : c.A ≤ √(2 * κ) * l.H + r.A

/-- The third inequality handles both T and A. -/
structure Weights (q z a b : ℝ) : Prop where
  hq : 1 ≤ q
  hz : 0 < z
  hz1 : z ≤ 1
  ha : 0 ≤ a
  hb : 0 ≤ b
  first : √2 * (a + z) ≤ q * a
  second : a + b + 2 * z ≤ q * b
  third : 2 * b + 2 * z ≤ q

/-- The fourth component has weight 1 / √2. -/
structure Bound (a b M : ℝ) (c : Costs) : Prop where
  S : c.S ≤ M * a
  H : c.H ≤ M * b
  T : c.T ≤ M
  A : √2 * c.A ≤ M

/-- A tree with D levels remaining, E right turns remaining, i already taken.
C absorbs a common leaf constant including the reciprocal of the smallest weight. -/
inductive Recurrence (κ C a b : ℝ) : ℕ → ℕ → ℕ → Costs → Prop where
  | leaf {D E i : ℕ} {c : Costs} (small : Bound a b (C * 2 ^ i) c) :
      Recurrence κ C a b D E i c
  | split {D E i : ℕ} {l r c : Costs}
      (left : Recurrence κ C a b D (E + 1) i l)
      (right : Recurrence κ C a b D E (i + 1) r)
      (join : Join κ l r c) :
      Recurrence κ C a b (D + 1) (E + 1) i c

variable {κ C q z a b M N : ℝ} {D E i : ℕ} {l r c : Costs}

theorem Bound.mono (h : Bound a b M c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hMN : M ≤ N) : Bound a b N c :=
  ⟨h.S.trans (mul_le_mul_of_nonneg_right hMN ha),
   h.H.trans (mul_le_mul_of_nonneg_right hMN hb), h.T.trans hMN, h.A.trans hMN⟩

private theorem one_le_root (hk : 1 ≤ κ) : 1 ≤ √κ := by
  simpa using Real.sqrt_le_sqrt hk

/-- Induction step with M the scale on the left. At the same depth, spending
a right turn multiplies the scale by 2z. -/
theorem split_bound (w : Weights q z a b) (hk : 1 ≤ κ) (hM : 0 ≤ M)
    (j : Join κ l r c) (hl : Bound a b M l) (hr : Bound a b (2 * z * M) r) :
    Bound a b (√κ * M * q) c := by
  have hz := w.hz
  have hK := Real.sqrt_nonneg κ
  have h2 : 0 < √2 := by positivity
  have hh : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2k : √(2 * κ) = √2 * √κ := Real.sqrt_mul (by norm_num) _
  have hMx : 0 ≤ √κ * M := mul_nonneg hK hM
  have hr' := hr.mono w.ha w.hb (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hM (one_le_root hk)) (show 0 ≤ 2 * z by positivity))
  have ha : r.A ≤ √2 * z * (√κ * M) := by
    apply (mul_le_mul_iff_right₀ h2).mp
    calc
      _ ≤ _ := hr'.A
      _ = _ := by rw [← mul_assoc (√2), ← mul_assoc (√2), hh]
  constructor
  · calc
      _ ≤ _ := j.S
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hl.S (Real.sqrt_nonneg _)) ha
      _ = √κ * M * (√2 * (a + z)) := by rw [h2k]; ring
      _ ≤ _ := by rw [mul_assoc (√κ * M) q a]; exact mul_le_mul_of_nonneg_left w.first hMx
  · calc
      _ ≤ _ := j.H
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hl.H hl.S) hK) hr'.T
      _ = √κ * M * (a + b + 2 * z) := by ring
      _ ≤ _ := by rw [mul_assoc (√κ * M) q b]; exact mul_le_mul_of_nonneg_left w.second hMx
  · calc
      _ ≤ _ := j.T
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hl.H (by positivity)) hr'.T
      _ = √κ * M * (2 * b + 2 * z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w.third hMx
  · calc
      _ ≤ _ := mul_le_mul_of_nonneg_left j.A h2.le
      _ = √2 * (√(2 * κ) * l.H) + √2 * r.A := by rw [mul_add]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hl.H (Real.sqrt_nonneg _)) h2.le) hr'.A
      _ = √κ * M * (2 * b + 2 * z) := by
        rw [h2k, ← mul_assoc (√2), ← mul_assoc (√2), hh]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w.third hMx

/-- The weighted displacement estimate, simultaneously for every endpoint type. -/
theorem node_bound (w : Weights q z a b) (hk : 1 ≤ κ) (hc : 0 ≤ C)
    (tree : Recurrence κ C a b D E i c) :
    Bound a b (C * 2 ^ i * (√κ * q) ^ D * z⁻¹ ^ E) c := by
  have hz := w.hz
  have hq := w.hq
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  induction tree with
  | @leaf D E i c small =>
      apply small.mono w.ha w.hb
      have h1 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_root hk) hq) (n := D)
      have h2 := one_le_pow₀ (one_le_inv_iff₀.mpr ⟨hz, w.hz1⟩) (n := E)
      exact (le_mul_of_one_le_right (by positivity) h1).trans
        (le_mul_of_one_le_right (by positivity) h2)
  | @split D E i l r c _ _ j ihl ihr =>
      have hR : C * 2 ^ (i + 1) * (√κ * q) ^ D * z⁻¹ ^ E =
          2 * z * (C * 2 ^ i * (√κ * q) ^ D * z⁻¹ ^ (E + 1)) := by
        rw [pow_succ, pow_succ (z⁻¹)]
        field_simp

      rw [hR] at ihr
      have hP : C * 2 ^ i * (√κ * q) ^ (D + 1) * z⁻¹ ^ (E + 1) =
          √κ * (C * 2 ^ i * (√κ * q) ^ D * z⁻¹ ^ (E + 1)) * q := by
        rw [pow_succ]
        ring
      rw [hP]
      exact split_bound w hk (by positivity) j ihl ihr

theorem root_bound (w : Weights q z a b) (hk : 1 ≤ κ) (hc : 0 ≤ C)
    (tree : Recurrence κ C a b D E 0 c) :
    c.T ≤ C * (√κ * q) ^ D * z⁻¹ ^ E := by
  simpa using (node_bound w hk hc tree).T

/-- The ceilings in lines 2375 and 2455–2458 cost at most one extra factor q. -/
theorem depth_factor {d e k : ℝ} (w : Weights q z a b) (hk : 0 < k)
    (hD : (D : ℝ) ≤ d * logb 2 k + 1) (hE : (E : ℝ) ≤ e * logb 2 k) :
    q ^ D * z⁻¹ ^ E ≤ q * k ^ ((d * log q - e * log z) / log 2) := by
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one w.hq
  have hz := w.hz
  have hlq := log_nonneg w.hq
  have hlz := log_nonneg (one_le_inv_iff₀.mpr ⟨hz, w.hz1⟩)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul hq.ne' (by positivity),
      log_pow, log_pow, log_rpow hk]
  calc
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hD hlq) (mul_le_mul_of_nonneg_right hE hlz)
    _ = _ := by rw [Real.log_inv]; unfold Real.logb; ring

theorem valid_weights {d e u W : ℝ} (v : CostRoute.Valid e d q u W) :
    Weights q (CostRoute.zeta e) (CostRoute.aStar e q) (CostRoute.bStar e q) :=
  ⟨v.weights.lam_one.le, v.z_pos, v.z_lt.le, v.weights.a_pos.le, v.weights.b_pos.le,
    v.weights.a_eq.ge, v.weights.b_eq.ge, by linarith only [v.weights.root]⟩

/-- A certified row bounds the displacement of an arbitrary route by a constant
times the advertised power of k, with the conditioning factor left explicit. -/
theorem certified_root_bound {d e u W k : ℝ} (v : CostRoute.Valid e d q u W)
    (hk : 1 ≤ κ) (hc : 0 ≤ C) (hk1 : 1 ≤ k)
    (tree : Recurrence κ C (CostRoute.aStar e q) (CostRoute.bStar e q)
      ⌈d * logb 2 k⌉₊ ⌊e * logb 2 k⌋₊ 0 c) :
    c.T ≤ C * (√κ) ^ ⌈d * logb 2 k⌉₊ * q * k ^ W := by
  have hlg : 0 ≤ logb 2 k := div_nonneg (log_nonneg hk1) (log_nonneg (by norm_num))
  have hd : 0 ≤ d := zero_le_one.trans v.d_low.le
  have he : 0 ≤ e := le_trans (by norm_num) v.e_low
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hq : 0 ≤ q := zero_le_one.trans v.weights.lam_one.le
  have hpow := depth_factor (valid_weights v) hk0
    (Nat.ceil_lt_add_one (mul_nonneg hd hlg)).le (Nat.floor_le (mul_nonneg he hlg))
  have hW := hpow.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hk1 v.weight) hq)
  refine (root_bound (valid_weights v) hk hc tree).trans ?_
  rw [mul_pow, ← mul_assoc C, mul_assoc (C * √κ ^ _), mul_assoc (C * √κ ^ _)]
  exact mul_le_mul_of_nonneg_left hW (by positivity)

section Displacement

/-! Finite laws in lines 2433–2443. The pair (i,j) first chooses the left
route and then a middle route whose law may depend on the first draw. -/

open scoped RealInnerProductSpace

variable {I J X : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Nonnegative quadratic form of an average of orthogonal maps. -/
def Positive (p : I → ℝ) (V : I → X ≃ₗᵢ[ℝ] X) : Prop :=
  ∀ x : X, 0 ≤ ∑ i, p i * ⟪V i x, x⟫

/-- Conditional on a common image, two independent copies give a square. -/
theorem positive_leaf (p : I → ℝ) (g : I → X ≃ₗᵢ[ℝ] X) :
    Positive (fun ij : I × I => p ij.1 * p ij.2)
      (fun ij => (g ij.1).trans (g ij.2).symm) := by
  intro x
  have h := real_inner_self_nonneg (x := ∑ i, p i • g i x)
  rw [Fintype.sum_prod_type]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right] at h
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = p i * p j * ⟪(g j).symm (g i x), x⟫
  rw [(g j).symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  rw [real_inner_comm (g i x) (g j x), mul_assoc]

/-- Averaging conjugates preserves positivity with arbitrary dependence on i. -/
theorem positive_split (p : I → ℝ) (r : I → J → ℝ) (g : I → X ≃ₗᵢ[ℝ] X)
    (V : I → J → X ≃ₗᵢ[ℝ] X) (hp : ∀ i, 0 ≤ p i) (hV : ∀ i, Positive (r i) (V i)) :
    Positive (fun ij : I × J => p ij.1 * r ij.1 ij.2)
      (fun ij => ((g ij.1).trans (V ij.1 ij.2)).trans (g ij.1).symm) := by
  intro x
  rw [Fintype.sum_prod_type]
  apply Finset.sum_nonneg
  intro i _
  refine (mul_nonneg (hp i) (hV i (g i x))).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ = p i * r i j * ⟪(g i).symm (V i j (g i x)), x⟫
  rw [(g i).symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, mul_assoc]

/-- Positivity improves the squared bound on V - I from four to two. -/
theorem Positive.energy {p : I → ℝ} {V : I → X ≃ₗᵢ[ℝ] X}
    (h : Positive p V) (hm : ∑ i, p i = 1) (x : X) :
    ∑ i, p i * ‖V i x - x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
  calc
    _ = ∑ i, (p i * (2 * ‖x‖ ^ 2) - 2 * (p i * ⟪V i x, x⟫)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map]
      ring
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hm, one_mul]
      exact sub_le_self _ (mul_nonneg (by norm_num) (h x))

noncomputable def rms (p : I → ℝ) (x : I → X) : ℝ :=
  √(∑ i, p i * ‖x i‖ ^ 2)

omit [InnerProductSpace ℝ X] in
/-- Finite weighted triangle inequality, including zero weights. -/
theorem rms_add (p : I → ℝ) (x y : I → X) (hp : ∀ i, 0 ≤ p i) :
    rms p (fun i => x i + y i) ≤ rms p x + rms p y := by
  have hx : 0 ≤ ∑ i, p i * ‖x i‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  have hy : 0 ≤ ∑ i, p i * ‖y i‖ ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  have hxy : ∑ i, p i * ‖x i‖ * ‖y i‖ ≤ rms p x * rms p y := by
    unfold rms
    rw [← Real.sqrt_mul hx]
    apply Real.le_sqrt_of_sq_le
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
      (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    intro i _
    exact le_of_eq (by ring)
  unfold rms at *
  apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  calc
    _ ≤ ∑ i, (p i * ‖x i‖ ^ 2 + 2 * (p i * ‖x i‖ * ‖y i‖) + p i * ‖y i‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      refine (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x i) (y i)) 2) (hp i)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
      linarith only [hxy]

omit [InnerProductSpace ℝ X] in
/-- A conditioned law dominated by κ times the original law incurs the square
root of the density bound in a root mean square estimate. -/
theorem conditioning {p p' : I → ℝ} {x : I → X} {L : ℝ}
    (hk : 0 ≤ κ) (hL : 0 ≤ L) (h : ∀ i, p' i ≤ κ * p i) (h0 : rms p x ≤ L) :
    rms p' x ≤ √κ * L := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hk]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp h0).2 hk)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _))

omit [InnerProductSpace ℝ X] in
private theorem rms_eq {p : I → ℝ} {x y : I → X} (h : ∀ i, ‖x i‖ = ‖y i‖) :
    rms p x = rms p y := by
  unfold rms
  simp_rw [h]

private theorem undo_norm (h : X ≃ₗᵢ[ℝ] X) (x y : X) :
    ‖h.symm x - y‖ = ‖x - h y‖ := by
  rw [← h.norm_map (h.symm x - y), map_sub, h.apply_symm_apply]

/-- Independent or dependent choices of two different left routes. With both
upper bounds equal to √κ H this is row T. Taking √κ H and √κ S gives row H. -/
theorem distinct_endpoints (p : I → ℝ) (g h V : I → X ≃ₗᵢ[ℝ] X) (v : X)
    {L R M : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hg : rms p (fun i => g i v - v) ≤ L)
    (hh : rms p (fun i => h i v - v) ≤ R)
    (hV : rms p (fun i => V i v - v) ≤ M) :
    rms p (fun i => (h i).symm (V i (g i v)) - v) ≤ L + R + M := by
  let x := fun i => V i (g i v - v)
  let y := fun i => v - h i v
  let z := fun i => V i v - v
  have hx : rms p x ≤ L := by
    exact (rms_eq (fun i => (V i).norm_map (g i v - v))).trans_le hg
  have hy : rms p y ≤ R := by
    exact (rms_eq (fun i => norm_sub_rev v (h i v))).trans_le hh
  have hz : rms p z ≤ M := hV
  refine le_trans ?_ (add_le_add ((rms_add p x y hp).trans (add_le_add hx hy)) hz)
  refine le_trans ?_ (rms_add p (fun i => x i + y i) z hp)
  apply le_of_eq
  apply rms_eq
  intro i
  dsimp [x, y, z]
  rw [undo_norm, map_sub]
  congr 1
  abel

/-- A repeated left route saves a factor √2 in rows S and A. The second
draw depends on the first and only its conditional average has to be positive.
The hypothesis on the left cost can be supplied by 'conditioning'. -/
theorem same_endpoint (p : I → ℝ) (r : I → J → ℝ) (g : I → X ≃ₗᵢ[ℝ] X)
    (V : I → J → X ≃ₗᵢ[ℝ] X) (v : X) {L M : ℝ}
    (hk : 0 ≤ κ) (hL : 0 ≤ L) (hp : ∀ i, 0 ≤ p i) (hr : ∀ i j, 0 ≤ r i j)
    (hm : ∀ i, ∑ j, r i j = 1) (hV : ∀ i, Positive (r i) (V i))
    (hg : rms p (fun i => g i v - v) ≤ √κ * L)
    (hmid : rms (fun ij : I × J => p ij.1 * r ij.1 ij.2)
      (fun ij => V ij.1 ij.2 v - v) ≤ M) :
    rms (fun ij : I × J => p ij.1 * r ij.1 ij.2)
      (fun ij => (g ij.1).symm (V ij.1 ij.2 (g ij.1 v)) - v) ≤ √(2 * κ) * L + M := by
  let t := fun ij : I × J => p ij.1 * r ij.1 ij.2
  let x := fun ij : I × J => V ij.1 ij.2 (g ij.1 v - v) - (g ij.1 v - v)
  let y := fun ij : I × J => V ij.1 ij.2 v - v
  have ht : ∀ ij, 0 ≤ t ij := fun ij => mul_nonneg (hp _) (hr _ _)
  have hx : rms t x ≤ √(2 * κ) * L := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [Fintype.sum_prod_type, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
    have hs := (Real.sqrt_le_iff.mp hg).2
    rw [mul_pow, Real.sq_sqrt hk] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    dsimp [t, x]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm 2 (p i)]
    exact mul_le_mul_of_nonneg_left ((hV i).energy (hm i) (g i v - v)) (hp i)
  refine le_trans ?_ ((rms_add t x y ht).trans (add_le_add hx hmid))
  apply le_of_eq
  apply rms_eq
  rintro ⟨i,j⟩
  dsimp [x, y]
  rw [undo_norm, map_sub]
  congr 1
  abel

end Displacement

end Six.RouteWeights
