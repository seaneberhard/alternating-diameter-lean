import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Whole-cycle choice in the wide tests, paper.tex lines 3019–3028 and 3076.
Loss bounds are stated as sums, so that no cardinality is divided out in a
conditioning argument. The score threshold B is t β L.
-/

namespace Six.PromoCycles

open Finset Function

variable {α : Type*}

/-- Finite Markov estimate with the fraction of small observations made explicit. -/
lemma many_small (S : Finset α) (z : α → ℝ) (hz : ∀ x ∈ S, 0 ≤ z x)
    {b r : ℝ} (hb : 0 < b)
    (h : ∑ x ∈ S, z x ≤ (1 - r) * b * S.card) :
    r * S.card ≤ ((S.filter fun x => z x ≤ b).card : ℝ) := by
  have ht : (S.card : ℝ) * b ≤ (∑ x ∈ S, z x) +
      ((S.filter fun x => z x ≤ b).card : ℝ) * b := by
    calc
      _ = ∑ _x ∈ S, b := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, (z x + if z x ≤ b then b else 0) := by
        apply sum_le_sum
        intro x hx
        split
        · exact le_add_of_nonneg_left (hz x hx)
        · simpa using (not_le.mp ‹¬ z x ≤ b›).le
      _ = _ := by rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ hb
  linarith only [h, ht]

/-- Probability of retaining the wide draw for a finite uniform experiment.
Here z is the mean loss of the draw on the whole colour class. -/
theorem many_wide_draws (S : Finset α) (z : α → ℝ) (hz : ∀ x ∈ S, 0 ≤ z x)
    {B : ℝ} (hB : 0 < B) (h : ∑ x ∈ S, z x ≤ 0.99991 * B * S.card) :
    0.00002 * S.card ≤ ((S.filter fun x => z x ≤ 0.99993 * B).card : ℝ) := by
  apply many_small S z hz (by positivity)
  linarith only [h, show 0 ≤ B * S.card by positivity]

variable [DecidableEq α] {d D : ℕ} {C G : Finset (Finset α)} {B : ℝ}

lemma union_card (dis : (C : Set (Finset α)).PairwiseDisjoint id)
    (len : ∀ c ∈ C, c.card = d) : (C.biUnion id).card = C.card * d := by
  rw [card_biUnion dis]
  exact (sum_congr rfl len).trans (by rw [sum_const, smul_eq_mul])

/-- The wide data alone determine the choice. Any subfamily of the specified
size among the qualifying cycles works, allowing a fixed ordering for ties. -/
theorem selectCycles (dis : (C : Set (Finset α)).PairwiseDisjoint id)
    (len : ∀ c ∈ C, c.card = d) (hd : 0 < d)
    (Z : α → ℝ) (hz : ∀ x ∈ C.biUnion id, 0 ≤ Z x) (hB : 0 < B)
    (h : ∑ x ∈ C.biUnion id, Z x ≤ 0.99993 * B * (C.biUnion id).card) :
    ∃ G ⊆ C, G.card = ⌈0.00001 * (C.biUnion id).card / (d : ℝ)⌉₊ ∧
      0.00001 * (C.biUnion id).card ≤ ((G.biUnion id).card : ℝ) ∧
      (∑ x ∈ G.biUnion id, Z x) ≤ 0.99996 * B * (G.biUnion id).card ∧
      ∀ c ∈ G, (∑ x ∈ c, Z x) ≤ 0.99996 * B * d ∧
        0.00004 * d ≤ ((c.filter fun x => Z x ≤ B).card : ℝ) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let T := C.filter fun c => (∑ x ∈ c, Z x) ≤ 0.99996 * B * d
  have nonneg (c) (hc : c ∈ C) : ∀ x ∈ c, 0 ≤ Z x :=
    fun x hx => hz x (mem_biUnion.mpr ⟨c, hc, hx⟩)
  have ht : 0.00002 * C.card ≤ (T.card : ℝ) := by
    apply many_small C (fun c => ∑ x ∈ c, Z x)
      (fun c hc => sum_nonneg (nonneg c hc)) (by positivity)
    rw [sum_biUnion dis, union_card dis len, Nat.cast_mul] at h
    simp only [id_eq] at h
    linarith only [h, show 0 ≤ B * C.card * d by positivity]
  have ht' : 0.00001 * (C.biUnion id).card / (d : ℝ) ≤ (T.card : ℝ) := by
    rw [div_le_iff₀ hd', union_card dis len, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [ht, Nat.cast_nonneg (α := ℝ) C.card]) hd'.le
  obtain ⟨G, hG, nG⟩ := exists_subset_card_eq (Nat.ceil_le.mpr ht')
  have sub : G ⊆ C := hG.trans (filter_subset _ _)
  have dis' : (G : Set (Finset α)).PairwiseDisjoint id :=
    fun _ hc _ hc' hne => dis (sub hc) (sub hc') hne
  have len' (c) (hc : c ∈ G) := len c (sub hc)
  have cap (c) (hc : c ∈ G) : (∑ x ∈ c, Z x) ≤ 0.99996 * B * d :=
    (mem_filter.mp (hG hc)).2
  refine ⟨G, sub, nG, ?_, ?_, ?_⟩
  · rw [union_card dis' len', Nat.cast_mul, nG, ← div_le_iff₀ hd']
    exact Nat.le_ceil _
  · rw [sum_biUnion dis', union_card dis' len', Nat.cast_mul]
    calc
      _ ≤ ∑ _c ∈ G, 0.99996 * B * d := sum_le_sum cap
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  · intro c hc
    refine ⟨cap c hc, ?_⟩
    rw [← len' c hc]
    apply many_small c Z (nonneg c (sub hc)) hB
    rw [len' c hc]
    linarith only [cap c hc]


/-- A segment of d consecutive iterates. -/
def orbitBlock (u : α → α) (d : ℕ) (x : α) : Finset α :=
  (range d).image fun j => u^[j] x

variable {u : α → α} {x y : α}

omit [DecidableEq α] in
lemma block_inj (hx : minimalPeriod u x = d) :
    Set.InjOn (fun j => u^[j] x) (range d) := by
  intro i hi j hj
  exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
    ((mem_range.mp hi).trans_eq hx.symm) ((mem_range.mp hj).trans_eq hx.symm)).mp

lemma block_card (hx : minimalPeriod u x = d) : (orbitBlock u d x).card = d := by
  rw [orbitBlock, card_image_of_injOn (block_inj hx), card_range]

lemma block_iterate (hd : 0 < d) (hx : minimalPeriod u x = d) (i : ℕ) :
    u^[i] x ∈ orbitBlock u d x := by
  refine mem_image.mpr ⟨i % d, mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
  rw [← hx, iterate_mod_minimalPeriod_eq]

lemma block_member (hd : 0 < d) (hx : minimalPeriod u x = d)
    (hy : y ∈ orbitBlock u d x) :
    minimalPeriod u y = d ∧ orbitBlock u d y = orbitBlock u d x := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  have hi : minimalPeriod u (u^[i] x) = d :=
    (minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.mp
      (hd.trans_eq hx.symm)) i).trans hx
  refine ⟨hi, eq_of_subset_of_card_le ?_ (by rw [block_card hi, block_card hx])⟩
  intro z hz
  obtain ⟨j, _, rfl⟩ := mem_image.mp hz
  rw [← iterate_add_apply]
  exact block_iterate hd hx _

/-- The colour class of least period d partitions into actual disjoint d-cycles. -/
lemma colour_partition (hd : 0 < d) (F : Finset α)
    (hF : ∀ x, x ∈ F ↔ minimalPeriod u x = d) :
    ∃ C : Finset (Finset α), C.biUnion id = F ∧
      (C : Set (Finset α)).PairwiseDisjoint id ∧ (∀ c ∈ C, c.card = d) ∧
      ∀ c ∈ C, ∀ x ∈ c, minimalPeriod u x = d ∧ orbitBlock u d x = c := by
  let C := F.image (orbitBlock u d)
  have hc (c) (h : c ∈ C) (x) (hx : x ∈ c) :
      minimalPeriod u x = d ∧ orbitBlock u d x = c := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    exact block_member hd ((hF y).mp hy) hx
  refine ⟨C, ?_, ?_, ?_, hc⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨c, h, hx⟩ := mem_biUnion.mp hx
      exact (hF x).mpr (hc c h x hx).1
    · intro hx
      exact mem_biUnion.mpr ⟨_, mem_image_of_mem (orbitBlock u d) hx,
        block_iterate hd ((hF x).mp hx) 0⟩
  · intro c h c' h' ne
    apply disjoint_left.mpr
    intro x hx hx'
    exact ne ((hc c h x hx).2.symm.trans (hc c' h' x hx').2)
  · intro c h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact block_card ((hF x).mp hx)

/-- Uniform shift in the interval 0 ≤ j < D. -/
noncomputable def shifted (u : α → α) (D : ℕ) (p : α → ℝ) (x : α) : ℝ :=
  (∑ j ∈ range D, p (u^[j] x)) / D

lemma block_sum (hx : minimalPeriod u x = d) (p : α → ℝ) (k : ℕ) :
    (∑ j ∈ range (k * d), p (u^[j] x)) =
      (k : ℝ) * ∑ y ∈ orbitBlock u d x, p y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift (j : ℕ) : u^[k * d + j] x = u^[j] x := by
      rw [add_comm, iterate_add_apply]
      have fix : u^[k * d] x = x := by
        rw [← hx, ← iterate_mod_minimalPeriod_eq, Nat.mul_mod_left, iterate_zero_apply]
      rw [fix]
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    simp_rw [hshift]
    exact (sum_image (f := p) (block_inj hx)).symm

/-- The final incomplete period is discarded. The explicit condition 4d ≤ D
suffices for the loss permitted by line 3028. -/
lemma shifted_lower (hd : 0 < d) (hD : 4 * d ≤ D)
    (hx : minimalPeriod u x = d) (p : α → ℝ) (hp : ∀ y, 0 ≤ p y)
    (h : 0.00004 * d ≤ ∑ y ∈ orbitBlock u d x, p y) :
    0.00003 ≤ shifted u D p x := by
  have Dpos : 0 < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have size : 3 * (D : ℝ) ≤ 4 * (D / d : ℕ) * (d : ℝ) := by
    have div : D < D / d * d + d := Nat.lt_div_mul_add hd
    have hnat : 3 * D ≤ 4 * (D / d) * d := by rw [mul_assoc]; omega
    exact_mod_cast hnat
  rw [shifted, le_div_iff₀ Dpos]
  calc
    _ ≤ (D / d : ℕ) * (0.00004 * (d : ℝ)) := by linarith only [size]
    _ ≤ (D / d : ℕ) * ∑ y ∈ orbitBlock u d x, p y :=
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = ∑ j ∈ range (D / d * d), p (u^[j] x) := (block_sum hx p _).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (range_mono (Nat.div_mul_le_self D d)) (fun _ _ _ => hp _)


/-- At least four parts in 100000 of H are on cycles whose mean narrow
success is at least four parts in 100000. Equal lengths allow the equivalent
count of cycles. -/
lemma many_narrow_cycles (dis : (G : Set (Finset α)).PairwiseDisjoint id)
    (len : ∀ c ∈ G, c.card = d) (hd : 0 < d) (p : α → ℝ) (hp : ∀ x, p x ≤ 1)
    (h : 0.00009 * (G.biUnion id).card ≤ ∑ x ∈ G.biUnion id, p x) :
    0.00004 * G.card ≤
      ((G.filter fun c => 0.00004 * d ≤ ∑ x ∈ c, p x).card : ℝ) := by
  let loss (c : Finset α) := (d : ℝ) - ∑ x ∈ c, p x
  have nonneg (c) (hc : c ∈ G) : 0 ≤ loss c := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ _x ∈ c, (1 : ℝ) := sum_le_sum fun x _ => hp x
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one, len c hc]
  have ht : 0.00004 * G.card ≤
      ((G.filter fun c => loss c ≤ 0.99996 * d).card : ℝ) := by
    apply many_small G loss nonneg (by positivity)
    rw [sum_biUnion dis, union_card dis len, Nat.cast_mul] at h
    simp only [id_eq] at h
    unfold loss
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith only [h, show 0 ≤ (G.card : ℝ) * d by positivity]
  refine ht.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro c hc
  obtain ⟨hc, hle⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨hc, ?_⟩
  unfold loss at hle
  linarith only [hle]

/-- Joint success at a letter, conditional on the wide data. The square is
the product of two independent narrow tests with the same law. -/
noncomputable def joint (u : α → α) (D : ℕ) (Z : α → ℝ) (B : ℝ)
    (p : α → ℝ) (x : α) : ℝ :=
  if Z x ≤ B then (shifted u D p x) ^ 2 else 0

omit [DecidableEq α] in
lemma joint_nonneg (u : α → α) (D : ℕ) (Z : α → ℝ) (B : ℝ) (p : α → ℝ) (x : α) :
    0 ≤ joint u D Z B p x := by
  unfold joint
  split <;> positivity

theorem shifted_coverage (dis : (G : Set (Finset α)).PairwiseDisjoint id)
    (len : ∀ c ∈ G, c.card = d) (hd : 0 < d) (hD : 4 * d ≤ D)
    (cyc : ∀ c ∈ G, ∀ x ∈ c, minimalPeriod u x = d ∧ orbitBlock u d x = c)
    (Z : α → ℝ) (wide : ∀ c ∈ G, 0.00004 * d ≤ ((c.filter fun x => Z x ≤ B).card : ℝ))
    (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (hp' : ∀ x, p x ≤ 1)
    (h : 0.00009 * (G.biUnion id).card ≤ ∑ x ∈ G.biUnion id, p x) :
    0.00004 * 0.00004 * 0.00003 ^ 2 * (G.biUnion id).card ≤
      ∑ x ∈ G.biUnion id, joint u D Z B p x := by
  let J := G.filter fun c => 0.00004 * d ≤ ∑ x ∈ c, p x
  have count : 0.00004 * G.card ≤ (J.card : ℝ) :=
    many_narrow_cycles dis len hd p hp' h
  have on_cycle (c) (hc : c ∈ J) :
      0.00004 * d * 0.00003 ^ 2 ≤ ∑ x ∈ c, joint u D Z B p x := by
    obtain ⟨hc, hmean⟩ := mem_filter.mp hc
    calc
      _ ≤ ((c.filter fun x => Z x ≤ B).card : ℝ) * 0.00003 ^ 2 :=
        mul_le_mul_of_nonneg_right (wide c hc) (sq_nonneg _)
      _ = ∑ _x ∈ c.filter (fun x => Z x ≤ B), (0.00003 : ℝ) ^ 2 :=
        by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ c.filter (fun x => Z x ≤ B), joint u D Z B p x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hx, hz⟩ := mem_filter.mp hx
        obtain ⟨hper, hblock⟩ := cyc c hc x hx
        rw [joint, ite_eq_left hz]
        exact pow_le_pow_left₀ (by norm_num)
          (shifted_lower hd hD hper p hp (by rw [hblock]; exact hmean)) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => joint_nonneg _ _ _ _ _ _)
  rw [sum_biUnion dis, union_card dis len, Nat.cast_mul]
  calc
    _ ≤ (J.card : ℝ) * (0.00004 * d * 0.00003 ^ 2) := by
      linarith only [mul_le_mul_of_nonneg_right count (Nat.cast_nonneg (α := ℝ) d)]
    _ = ∑ _c ∈ J, (0.00004 : ℝ) * d * 0.00003 ^ 2 :=
      by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ J, ∑ x ∈ c, joint u D Z B p x := sum_le_sum on_cycle
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sum_nonneg fun _ _ => joint_nonneg _ _ _ _ _ _)


/-- Lines 3023–3028 and 3076. Selection precedes the choice of the narrow law.
The selected H has cardinality independent of the wide outcomes. The score p is
unshifted narrow success for that H. -/
theorem choose_for_wide (hd : 0 < d) (hD : 4 * d ≤ D)
    (F : Finset α) (hF : ∀ x, x ∈ F ↔ minimalPeriod u x = d)
    (Z : α → ℝ) (hZ : ∀ x ∈ F, 0 ≤ Z x) (hB : 0 < B)
    (h : ∑ x ∈ F, Z x ≤ 0.99993 * B * F.card) :
    ∃ H ⊆ F, H.card = ⌈0.00001 * F.card / (d : ℝ)⌉₊ * d ∧
      0.00001 * F.card ≤ (H.card : ℝ) ∧
      (∀ x ∈ H, ∀ i : ℕ, u^[i] x ∈ H) ∧
      (∑ x ∈ H, Z x) ≤ 0.99996 * B * H.card ∧
      ∀ p : α → ℝ, (∀ x, 0 ≤ p x) → (∀ x, p x ≤ 1) →
        0.00009 * H.card ≤ ∑ x ∈ H, p x →
        0.00001 * 0.00004 * 0.00004 * 0.00003 ^ 2 * F.card ≤
          ∑ x ∈ F, joint u D Z B p x := by
  obtain ⟨C, rfl, dis, len, cyc⟩ := colour_partition hd F hF
  obtain ⟨G, sub, nG, size, cost, good⟩ := selectCycles dis len hd Z hZ hB h
  have sub' : G.biUnion id ⊆ C.biUnion id := by
    intro x hx
    obtain ⟨c, hc, hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨c, sub hc, hx⟩
  have dis' : (G : Set (Finset α)).PairwiseDisjoint id :=
    fun _ hc _ hc' hne => dis (sub hc) (sub hc') hne
  have len' (c) (hc : c ∈ G) := len c (sub hc)
  refine ⟨G.biUnion id, sub', ?_, size, ?_, cost, ?_⟩
  · rw [union_card dis' len', nG]
  · intro x hx i
    obtain ⟨c, hc, hx⟩ := mem_biUnion.mp hx
    obtain ⟨hper, heq⟩ := cyc c (sub hc) x hx
    exact mem_biUnion.mpr ⟨c, hc, heq ▸ block_iterate hd hper i⟩
  · intro p hp hp' hmean
    have cover := shifted_coverage dis' len' hd hD (fun c hc => cyc c (sub hc))
      Z (fun c hc => (good c hc).2) p hp hp' hmean
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub'
      (fun x _ _ => joint_nonneg u D Z B p x))
    linarith only [cover, size]

end Six.PromoCycles
