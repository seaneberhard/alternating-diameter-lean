import Reduction.Restriction

/-! §7. Select the comparison mode before drawing paths. Conditioning
is on the moved count of each permutation. We transfer complete pairs of
traces, without any independence assumption after exposing a path. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading
open Classical Nest Cube Paths Arrows Finish

variable {n k t u a L : ℕ} {B S : Finset (A n)} {μ : Law B}
  {P : Finset (Fin n)} {r : ℝ} {h : Finset (Fin n) → A n}

/-- Simultaneous control of every moved count and at most 2L arrows.
Counting padded specifications separately costs at most n^(6L+2). -/
theorem few_bad (a : Nest.Range n k t u (k/2)) (e : k/2 + 4*L ≤ k)
    (law : μ.Mixes (Tuples n k) (precision n k))
    (cost : Nest.rate n k t u (k/2) ≤ ((n:ℝ)^(100*L+3))⁻¹)
    (h : Finset (Fin n) → A n) :
    (Law.uniform (layer_ready (a.ab.trans a.bn).le)).prob
      (fun P => ¬careful μ h u (2*L) ((n:ℝ)^(20*L))⁻¹ P) ≤ (n:ℝ)⁻¹ := by
  have hn := a.large
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  let ρ := Law.uniform (layer_ready (a.ab.trans a.bn).le)
  have g (y : Spec n (2*L)) (_ : y ∈ univ) :
      ρ.mean (fun P => |testErr μ h u y P|) ≤ Nest.rate n k t u (k/2) :=
    Nest.larger a law (U:=asksFor y.2) (by have := asksFor_card y.2; omega)
      (specTest_q h y) (specTest_size (by omega) h y)
  have ep : 0 < ((n:ℝ)^(20*L))⁻¹ := by positivity
  refine le_trans (ρ.prob_mono ?_) (ρ.bad_cost univ (testErr μ h u) ep g ?_)
  · exact fun _ _ ne all => ne (fun y => all y (mem_univ _))
  rw [card_univ]
  have nn : 0 ≤ Nest.rate n k t u (k/2) := by unfold Nest.rate precision; positivity
  have spec : (Fintype.card (Spec n (2*L)):ℝ) ≤ (n:ℝ)^(3*(2*L)+2) := by
    exact_mod_cast spec_bound (by omega : 2 ≤ n) (2*L)
  refine (mul_le_mul spec cost nn (by positivity)).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_assoc, ← div_eq_inv_mul,
    ← div_eq_inv_mul, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity),
    ← pow_succ, ← pow_add]
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by omega)

/-- Price of all records for a pair of paths of length L, with two
banks of a independent permutations each. -/
def pathError (n a L : ℕ) : ℝ :=
  (n:ℝ)^(2*L) * (((a+a:ℕ):ℝ) * (10*(n:ℝ)*((n:ℝ)^(20*L))⁻¹))

theorem pathError_le (hn : 16 ≤ n) (ha : a+a ≤ n) (hL : 1 ≤ L) :
    pathError n a L ≤ ((n:ℝ)^4)⁻¹ := by
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have upper : ((a+a:ℕ):ℝ) * (10*(n:ℝ)) ≤ (n:ℝ)^3 := by
    calc
      _ ≤ (n:ℝ) * ((n:ℝ)*n) := by
        exact mul_le_mul (Nat.cast_le.mpr ha)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 10 ≤ n by omega)) np.le)
          (by positivity) np.le
      _ = _ := by ring
  rw [pathError, ← mul_assoc ((a+a:ℕ):ℝ) (10*(n:ℝ)), ← mul_assoc,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper
    (by positivity : 0 ≤ (n:ℝ)^(2*L))) (by positivity : 0 ≤ (n:ℝ)^4)).trans ?_
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by omega)

variable {H K : Type*} {F : Finset H} {F' : Finset K}
  {κ : Law F} {κ' : Law F'} {V : H → Sym n} {V' : K → Sym n}

/-- Pick an actual mode of the uniform comparison and use the same
count under the short-word law. Compare the joint events before dividing. -/
theorem condition_mode (hn : 16 ≤ n) (hL : 1 ≤ L)
    (cmp : Close κ V κ' V' (2*L) ((n:ℝ)^(20*L))⁻¹) :
    ∃ c : Fin (n+1), (∀ d, κ'.prob (ofSize d V') ≤ κ'.prob (ofSize c V')) ∧
      ∃ w : 0 < κ.prob (ofSize c V), ∃ z : 0 < κ'.prob (ofSize c V'),
        Compared (κ.givenEvent w) V (κ'.givenEvent z) V' (2*L)
          (10*(n:ℝ)*((n:ℝ)^(20*L))⁻¹) := by
  obtain ⟨d,hd⟩ := common_size κ' V'
  obtain ⟨c,_,top⟩ := exists_max_image univ (fun j => κ'.prob (ofSize j V')) univ_nonempty
  have hc := hd.trans (top d (mem_univ d))
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have big : (16:ℝ) ≤ n := by exact_mod_cast hn
  have ep : 0 ≤ ((n:ℝ)^(20*L))⁻¹ := by positivity
  have sm : ((n:ℝ)^(20*L))⁻¹ ≤ ((n:ℝ)+1)⁻¹/2 := by
    rw [le_div_iff₀ (by norm_num), ← div_eq_inv_mul, div_le_iff₀ (by positivity),
      ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ (n:ℝ)) (show 2 ≤ 20*L by omega))
    nlinarith
  have low : ((n:ℝ)+1)⁻¹/2 ≤ κ.prob (ofSize c V) := by
    linarith only [hc, (abs_le.mp (cmp.base c)).1, sm]
  have w : 0 < κ.prob (ofSize c V) := lt_of_lt_of_le (by positivity) low
  have z : 0 < κ'.prob (ofSize c V') := lt_of_lt_of_le (by positivity) hc
  refine ⟨c,fun j => top j (mem_univ _),w,z,cmp.conditional w z ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right low (by positivity))
  rw [div_mul_eq_mul_div, ← div_eq_inv_mul, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right big ep, ep]

/-- Produce both conditional laws for the path argument. Every real
sample is realised with its original cost. The model and the transfer
apply simultaneously to all starting letters and path records. -/
theorem conditioned {μ : Law (ball S r)}
    (hn : 16 ≤ n) (hL : 1 ≤ L) (hr : 0 ≤ r) (f : Fixers S (2*r) u h)
    (e : (above u P).Nonempty) (hp : P.card < n)
    (good : careful μ h u (2*L) ((n:ℝ)^(20*L))⁻¹ P) (a : ℕ) :
    ∃ (D : Finset (Finset (Fin n) × A n)) (D' : Finset (Finset (Fin n) × Sym n))
      (ρ : Law D) (ρ' : Law D') (p : ℝ),
      1/4 ≤ p ∧ p ≤ 1 ∧
      Paths.Model (tapes ρ' (idealTurn h) (a+a)) P ((n:ℝ)-P.card) p ∧
      Transfer ρ (realTurn h) ρ' (idealTurn h) (2*L) (a+a) (pathError n a L) ∧
      ∀ y ∈ D, ∃ g ∈ ball S (4*r), g.val = realTurn h y ∧ Fixes P g.val := by
  have fixed (D : Finset (Fin n)) (hD : D ∈ above u P) (v : Sym n) :
      Fixes P (readout h D v) :=
    fun x hx => readout_fixes f (above_mem.mp hD).1 v ((above_mem.mp hD).2 hx)
  obtain ⟨c,_,w,z,cmp⟩ := condition_mode hn hL (good.close e)
  have np : 0 < (n:ℝ)-P.card := sub_pos.mpr (Nat.cast_lt.mpr hp)
  obtain ⟨lo,hi⟩ := count_range (P:=P)
    (fun y hy => fixed _ (mem_product.mp hy).1 _)
    (fun y hy => readout_moves f (above_mem.mp (mem_product.mp hy).1).1 _)
    rfl np z
  refine ⟨_,_,(((Law.uniform e).independent μ).givenEvent w),
    (((Law.uniform e).independent (randomPerm n)).givenEvent z),_,lo,hi,?_,?_,?_⟩
  · apply Blocks.tape_model (cond_sym (invariant e h) z)
      (fun y hy => fixed _ (mem_product.mp (mem_filter.mp hy).1).1 _) _
      rfl np (by positivity) hi
    intro y hy
    rw [mul_div_cancel₀ _ np.ne']
    exact Nat.cast_inj.mpr (mem_filter.mp hy).2
  · exact ⟨10*(n:ℝ)*((n:ℝ)^(20*L))⁻¹,by positivity,cmp,le_rfl⟩
  intro y hy
  obtain ⟨hD,hv⟩ := mem_product.mp (mem_filter.mp hy).1
  obtain ⟨g,hg,eq⟩ := readout_word f (above_mem.mp hD).1 hr (by positivity) hv
  refine ⟨g,ball_mono (by linarith) hg,eq,?_⟩
  rw [eq]
  exact fixed _ hD _

end Babai.Alt.Reading
end

