import Six.NestSquare
import Six.NestPower

/-!
# Products of two conjugates

Paper.tex lines 1046–1053 and 3198. The finite opening law is specified by
pointwise bounds on the images of at most four distinct letters. In particular
the choices below can be made from its actual support.
-/

noncomputable section
namespace Six.NestOpening

open Equiv Finset Classical Six.NestSquare

variable {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]

def avg (μ : Ω → ℝ) (f : Ω → ℝ) := ∑ i, μ i * f i

def pr (μ : Ω → ℝ) (P : Ω → Prop) : ℝ :=
  avg μ (fun i => if P i then 1 else 0)

variable {μ : Ω → ℝ} {g : Ω → Perm α}

private lemma avg_sum {β : Type*} (μ : Ω → ℝ) (s : Finset β) (f : β → Ω → ℝ) :
    avg μ (fun i => ∑ x ∈ s, f x i) = ∑ x ∈ s, avg μ (f x) := by
  simp only [avg, mul_sum]
  exact sum_comm

private lemma avg_mono (hμ : ∀ i, 0 ≤ μ i) {f h : Ω → ℝ} (le : ∀ i, f i ≤ h i) :
    avg μ f ≤ avg μ h :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hμ i)

private lemma nonneg (hμ : ∀ i, 0 ≤ μ i) (P : Ω → Prop) : 0 ≤ pr μ P :=
  sum_nonneg fun i _ => mul_nonneg (hμ i) (by dsimp; split <;> norm_num)

private lemma pr_mono (hμ : ∀ i, 0 ≤ μ i) {P Q : Ω → Prop}
    (le : ∀ i, P i → Q i) : pr μ P ≤ pr μ Q := by
  apply avg_mono hμ
  intro i
  by_cases h : P i
  · simp [h, le i h]
  · simp [h]; split <;> norm_num

private lemma union_bound {β : Type*} (hμ : ∀ i, 0 ≤ μ i)
    {P : Ω → Prop} (s : Finset β) (Q : β → Ω → Prop)
    (cover : ∀ i, P i → ∃ x ∈ s, Q x i) {cost : ℝ}
    (each : ∀ x ∈ s, pr μ (Q x) ≤ cost) : pr μ P ≤ s.card * cost := by
  calc
    _ ≤ avg μ (fun i => ∑ x ∈ s, if Q x i then 1 else 0) := by
      apply avg_mono hμ
      intro i
      have nn (x : β) (_ : x ∈ s) : 0 ≤ (if Q x i then (1:ℝ) else 0) := by
        split <;> norm_num
      by_cases h : P i
      · obtain ⟨x, hx, e⟩ := cover i h
        rw [ite_eq_left h]
        simpa only [ite_eq_left e] using single_le_sum nn hx
      · rw [ite_eq_right h]
        exact sum_nonneg nn
    _ = ∑ x ∈ s, pr μ (Q x) := avg_sum μ s (fun x i => if Q x i then 1 else 0)
    _ ≤ ∑ _x ∈ s, cost := sum_le_sum each
    _ = _ := by simp

omit [Fintype α] in
private lemma hit (μ : Ω → ℝ) (f : Ω → α) (s : Finset α) :
    pr μ (fun i => f i ∈ s) = ∑ x ∈ s, pr μ (fun i => f i = x) := by
  unfold pr
  rw [← avg_sum]
  congr 1
  funext i
  dsimp
  by_cases hi : f i ∈ s
  · rw [sum_eq_single_of_mem (f i) hi]
    · simp [hi]
    · intro y _ hy; simp [Ne.symm hy]
  · rw [sum_eq_zero]
    · simp [hi]
    · intro x hx; simp [show f i ≠ x from fun e => hi (e.symm ▸ hx)]

omit [Fintype α] [DecidableEq α] in
private lemma avg_count (μ : Ω → ℝ) (s : Finset α) (Q : α → Ω → Prop) [∀ x i, Decidable (Q x i)] :
    avg μ (fun i => ((s.filter (fun x => Q x i)).card : ℝ)) =
      ∑ x ∈ s, pr μ (Q x) := by
  unfold pr
  rw [← avg_sum]
  congr 1
  funext i
  have he : ((s.filter (fun x => Q x i)).card : ℝ) =
      ∑ x ∈ s, if Q x i then (1 : ℝ) else 0 := by simp
  rw [he]
  exact sum_congr rfl fun x _ => by by_cases e : Q x i <;> simp [e]

local notation "n" => (Fintype.card α : ℝ)

/-- The marginal bounds suffice also when some specified images coincide.
The law may be supported on any set of available short conjugators. -/
structure Opening (μ : Ω → ℝ) (g : Ω → Perm α) : Prop where
  nonneg : ∀ i, 0 ≤ μ i
  mass : ∑ i, μ i = 1
  single : ∀ x a, 0.9999999 / n ≤ pr μ (fun i => g i x = a) ∧
    pr μ (fun i => g i x = a) ≤ 1.0000001 / n
  pair : ∀ x y, x ≠ y → ∀ a b,
    pr μ (fun i => g i x = a ∧ g i y = b) ≤ 1.0000001 / n ^ 2
  triple : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ∀ a b c,
    pr μ (fun i => g i x = a ∧ g i y = b ∧ g i z = c) ≤ 2 / n ^ 3
  quad : ∀ x y u v, x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v →
    ∀ a b c d,
    pr μ (fun i => g i x = a ∧ g i y = b ∧ g i u = c ∧ g i v = d) ≤ 2 / n ^ 4

def letters (p : Perm α) := univ.filter fun x => p x = x

@[simp] lemma mem_letters {x : α} {p : Perm α} : x ∈ letters p ↔ p x = x := by
  simp [letters]

omit [Fintype α] [DecidableEq α] in
private lemma turn (p v : Perm α) (x y : α) :
    product p v x = y ↔ p (v x) = v (p⁻¹ y) := by
  change p (v.symm (p (v x))) = y ↔ p (v x) = v (p.symm y)
  rw [← Equiv.eq_symm_apply, Equiv.symm_apply_eq]

namespace Opening
variable (h : Opening μ g) (hn : 0 < (Fintype.card α : ℝ))

include h hn

omit [DecidableEq α] in
private lemma one_arrow (p : Perm α) (x u : α) (hxu : x ≠ u) :
    pr μ (fun i => p (g i x) = g i u) ≤ 2 / n := by
  apply (union_bound h.nonneg univ (fun a i => g i x = a ∧ g i u = p a)
    (fun i hi => ⟨_, mem_univ _, rfl, hi.symm⟩) (fun a _ => h.pair x u hxu a (p a))).trans
  rw [card_univ]
  field_simp
  norm_num

omit [DecidableEq α] in
private lemma path (p : Perm α) (x y z : α) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pr μ (fun i => p (g i x) = g i y ∧ p (g i y) = g i z) ≤ 2 / n ^ 2 := by
  apply (union_bound h.nonneg univ
    (fun a i => g i x = a ∧ g i y = p a ∧ g i z = p (p a)) ?_
    (fun a _ => h.triple x y z hxy hxz hyz a (p a) (p (p a)))).trans
  · rw [card_univ]
    field_simp
    exact le_rfl
  · intro i hi
    exact ⟨_, mem_univ _, rfl, hi.1.symm, by rw [hi.1, hi.2]⟩

private lemma two_arrows (p : Perm α) (x y u v : α) (hxy : x ≠ y) (huv : u ≠ v)
    (hxu : x ≠ u) (hyv : y ≠ v) (ns : ¬ (y = u ∧ x = v)) :
    pr μ (fun i => p (g i x) = g i u ∧ p (g i y) = g i v) ≤ 2 / n ^ 2 := by
  by_cases hyu : y = u
  · subst u
    exact h.path hn p x y v hxy (fun e => ns ⟨rfl, e⟩) hyv
  by_cases hxv : x = v
  · subst v
    exact (pr_mono h.nonneg (fun _ e => And.intro e.2 e.1)).trans
      (h.path hn p y x u hxy.symm hyu hxu)
  apply (union_bound h.nonneg (univ ×ˢ univ)
    (fun a i => g i x = a.1 ∧ g i y = a.2 ∧ g i u = p a.1 ∧ g i v = p a.2)
    (fun i e => ⟨(g i x, g i y), by simp, rfl, rfl, e.1.symm, e.2.symm⟩)
    (fun a _ => h.quad x y u v hxy hxu hxv hyu hyv huv a.1 a.2 (p a.1) (p a.2))).trans
  rw [card_product, card_univ, Nat.cast_mul]
  field_simp
  exact le_rfl


omit hn in
private lemma loops (p : Perm α) (x y : α) (hxy : x ≠ y) :
    pr μ (fun i => g i x ∈ letters p ∧ g i y ∈ letters p) ≤
      1.0000001 * (fixed p / n) ^ 2 := by
  apply (union_bound h.nonneg (letters p ×ˢ letters p)
    (fun a i => g i x = a.1 ∧ g i y = a.2)
    (fun i e => ⟨(g i x, g i y), mem_product.mpr e, rfl, rfl⟩)
    (fun a _ => h.pair x y hxy a.1 a.2)).trans
  rw [card_product, Nat.cast_mul]
  change fixed p * fixed p * _ ≤ _
  exact le_of_eq (by ring)

omit h hn

/-- Number of common fixed letters, counted before the multiplication. -/
def common (p v : Perm α) : ℝ :=
  (((letters p).filter fun x => v x ∈ letters p).card : ℝ)

private lemma common_le (p v : Perm α) : common p v ≤ fixed (product p v) := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨ha, hb⟩ := mem_filter.mp hx
  have he : p⁻¹ x = x := (Equiv.symm_apply_eq p).mpr (mem_letters.mp ha).symm
  exact mem_filter.mpr ⟨mem_univ _, (turn p v x x).mpr (by rw [he]; exact mem_letters.mp hb)⟩

omit [Fintype α] [DecidableEq α] in
private lemma avg_count_sq (μ : Ω → ℝ) (s : Finset α) (Q : α → Ω → Prop) [∀ x i, Decidable (Q x i)] :
    avg μ (fun i => ((s.filter (fun x => Q x i)).card : ℝ) ^ 2) =
      ∑ x ∈ s, ∑ y ∈ s, pr μ (fun i => Q x i ∧ Q y i) := by
  unfold pr
  simp only [← avg_sum]
  congr 1
  funext i
  have he : ((s.filter (fun x => Q x i)).card : ℝ) =
      ∑ x ∈ s, if Q x i then (1 : ℝ) else 0 := by simp
  rw [sq, he, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases a : Q x i <;> by_cases b : Q y i <;> simp [a,b]

include h hn

omit hn in
private lemma common_avg (p : Perm α) :
    0.9999999 * (fixed p ^ 2 / n) ≤ avg μ (fun i => common p (g i)) ∧
    avg μ (fun i => common p (g i)) ≤ 1.0000001 * (fixed p ^ 2 / n) := by
  unfold common
  rw [avg_count μ (letters p) (fun x i => g i x ∈ letters p)]
  simp_rw [hit]
  have he (c : ℝ) : (∑ _x ∈ letters p, ∑ _y ∈ letters p, c / n) =
      c * (fixed p ^ 2 / n) := by
    simp only [sum_const, nsmul_eq_mul]
    change fixed p * (fixed p * _) = _
    ring
  rw [← he, ← he]
  exact ⟨sum_le_sum fun x _ => sum_le_sum fun y _ => (h.single x y).1,
    sum_le_sum fun x _ => sum_le_sum fun y _ => (h.single x y).2⟩

omit hn in
private lemma common_second (p : Perm α) :
    avg μ (fun i => common p (g i) ^ 2) ≤
      avg μ (fun i => common p (g i)) + 1.0000001 * (fixed p ^ 2 / n) ^ 2 := by
  let S := letters p
  let Q (x : α) (i : Ω) := g i x ∈ S
  let c := 1.0000001 * (fixed p / n) ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  have bound (x y : α) : pr μ (fun i => Q x i ∧ Q y i) ≤
      (if x = y then pr μ (Q x) else 0) + c := by
    by_cases he : x = y
    · subst y
      simp [hc]
    · rw [ite_eq_right he, zero_add]
      exact h.loops p x y he
  unfold common
  rw [avg_count_sq μ (letters p) (fun x i => g i x ∈ letters p),
    avg_count μ (letters p) (fun x i => g i x ∈ letters p)]
  apply (sum_le_sum fun x (_ : x ∈ S) => sum_le_sum fun y (_ : y ∈ S) => bound x y).trans
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  have he : (∑ x ∈ S, ∑ y ∈ S, if x = y then pr μ (Q x) else 0) =
      ∑ x ∈ S, pr μ (Q x) := by
    apply sum_congr rfl
    intro x hx
    rw [sum_ite_eq, ite_eq_left hx]
  rw [he]
  change _ + fixed p * (fixed p * c) ≤ _
  unfold c
  exact le_of_eq (by ring)

private lemma fixed_avg (p : Perm α) :
    avg μ (fun i => fixed (product p (g i))) ≤ avg μ (fun i => common p (g i)) + 2 := by
  let Q (x : α) (i : Ω) := g i x ∈ letters p
  have bound (x : α) : pr μ (fun i => product p (g i) x = x) ≤
      (if x ∈ letters p then pr μ (Q x) else 0) + 2 / n := by
    by_cases hx : x ∈ letters p
    · rw [ite_eq_left hx]
      have he : p⁻¹ x = x := (Equiv.symm_apply_eq p).mpr (mem_letters.mp hx).symm
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact pr_mono h.nonneg fun i hi => mem_letters.mpr (by
        have E := (turn p (g i) x x).mp hi
        rwa [he] at E)
    · rw [ite_eq_right hx, zero_add]
      have he : x ≠ p⁻¹ x := fun e => hx (mem_letters.mpr
        ((Equiv.symm_apply_eq p).mp e.symm).symm)
      exact (pr_mono h.nonneg fun i hi => (turn p (g i) x x).mp hi).trans
        (h.one_arrow hn p x _ he)
  change avg μ (fun i => ((univ.filter fun x => product p (g i) x = x).card : ℝ)) ≤ _
  rw [avg_count μ univ (fun x i => product p (g i) x = x)]
  apply (sum_le_sum fun x _ => bound x).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
  unfold common
  rw [avg_count μ (letters p) (fun x i => g i x ∈ letters p)]
  simp [Q, letters]


/-- The diagonal, double loop, isolated loops, swap and two remaining
non-loop arrows are charged separately. Some terms deliberately overlap. -/
private lemma pair_bound (p : Perm α) (x y : α) :
    pr μ (fun i => product p (g i) x = y ∧ product p (g i) y = x) ≤
      (if y = x then pr μ (fun i => product p (g i) x = x) else 0) +
      (if y = p x then 2 * (fixed p / n) ^ 2 + 2 / n else 0) +
      (if y = p⁻¹ x then 2 / n else 0) +
      (if x ∈ letters p then (if y ∈ letters p then 2 / n else 0) else 0) + 2 / n ^ 2 := by
  have b : 0 ≤ (if y = p x then 2 * (fixed p / n) ^ 2 + 2 / n else 0) := by
    split <;> positivity
  have c : 0 ≤ (if y = p⁻¹ x then 2 / n else 0) := by split <;> positivity
  have d : 0 ≤ (if x ∈ letters p then (if y ∈ letters p then 2 / n else 0) else 0) := by
    split_ifs <;> positivity
  have e : 0 ≤ 2 / n ^ 2 := by positivity
  have j : 0 ≤ 2 / n := by positivity
  have k := sq_nonneg (fixed p / n)
  by_cases hxy : x = y
  · subst y
    rw [ite_eq_left rfl]
    simp only [and_self]
    linarith only [b,c,d,e]
  rw [ite_eq_right (Ne.symm hxy), zero_add]
  simp_rw [turn]
  by_cases hx : x = p⁻¹ y
  · have ey : y = p x := (Equiv.eq_symm_apply p).mp hx |>.symm
    rw [ite_eq_left ey]
    by_cases hy : y = p⁻¹ x
    · have both := h.loops p x y hxy
      simp only [mem_letters] at both
      rw [← hx, ← hy, ite_eq_left rfl]
      linarith only [both,k,j,d,e]
    · have first := h.one_arrow hn p y _ hy
      apply (pr_mono h.nonneg fun _ hz => hz.2).trans
      linarith only [first,k,c,d,e]
  by_cases hy : y = p⁻¹ x
  · rw [ite_eq_left hy]
    apply (pr_mono h.nonneg fun _ hz => hz.1).trans
    linarith only [h.one_arrow hn p x _ hx,b,d,e]
  by_cases swap : y = p⁻¹ y ∧ x = p⁻¹ x
  · have mx := mem_letters.mpr ((Equiv.eq_symm_apply p).mp swap.2)
    have my := mem_letters.mpr ((Equiv.eq_symm_apply p).mp swap.1)
    rw [ite_eq_left mx, ite_eq_left my]
    apply (pr_mono h.nonneg fun _ hz => hz.1).trans
    linarith only [h.one_arrow hn p x _ hx,b,c,e]
  have huv : p⁻¹ y ≠ p⁻¹ x := (p⁻¹).injective.ne (Ne.symm hxy)
  linarith only [h.two_arrows hn p x y _ _ hxy huv hx hy swap,b,c,d]

omit h hn in
private lemma fixed_square_sum (μ : Ω → ℝ) (w : Ω → Perm α) :
    avg μ (fun i => fixed ((w i)^2)) =
      ∑ x : α, ∑ y : α, pr μ (fun i => w i x = y ∧ w i y = x) := by
  unfold fixed
  rw [avg_count μ univ (fun x i => (w i ^ 2) x = x)]
  apply sum_congr rfl
  intro x _
  unfold pr
  rw [← avg_sum]
  congr 1
  funext i
  rw [sum_eq_single_of_mem (w i x) (mem_univ _)]
  · simp [sq, Equiv.Perm.mul_apply]
  · intro y _ hy
    simp [Ne.symm hy]

/-- The estimate on fixed letters of the square uses at most four prescribed
images of a conjugator. Here the coarser constant 4 suffices for selection. -/
theorem square_avg (p : Perm α) :
    avg μ (fun i => fixed ((product p (g i)) ^ 2)) ≤
      avg μ (fun i => fixed (product p (g i))) + 4 * (fixed p ^ 2 / n) + 6 := by
  rw [fixed_square_sum μ (fun i => product p (g i))]
  apply (sum_le_sum fun x _ => sum_le_sum fun y _ => h.pair_bound hn p x y).trans
  have row (x : α) : (∑ y, if x ∈ letters p then (if y ∈ letters p then 2 / n else 0) else 0) =
      if x ∈ letters p then (letters p).card * (2 / n) else 0 := by
    by_cases hx : x ∈ letters p
    · simp only [ite_eq_left hx, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
        nsmul_eq_mul]
    · simp [hx]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, nsmul_eq_mul,
    card_univ, row]
  unfold fixed
  rw [avg_count μ univ (fun x i => product p (g i) x = x)]
  simp only [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
  unfold letters
  exact le_of_eq (by field_simp; ring)


omit h hn

private def score (m c f y : ℝ) : ℝ :=
  (c - m)^2 + m / 200 * (f - c) + m / 1000000 * y

private lemma avg_score {m : ℝ} {C F Y : Ω → ℝ} (mass : ∑ i, μ i = 1)
    (hm : 100000 ≤ m) (lo : 0.9999999 * m ≤ avg μ C)
    (hi : avg μ C ≤ 1.0000001 * m)
    (sq : avg μ (fun i => C i ^ 2) ≤ avg μ C + 1.0000001 * m ^ 2)
    (extra : avg μ F ≤ avg μ C + 2)
    (square : avg μ Y ≤ avg μ F + 4 * m + 6) :
    avg μ (fun i => score m (C i) (F i) (Y i)) < 0.00002 * m^2 := by
  have hm' : 0 < m := by linarith only [hm]
  have eq : avg μ (fun i => score m (C i) (F i) (Y i)) =
      avg μ (fun i => C i ^ 2) - 2 * m * avg μ C + m^2 +
      m / 200 * (avg μ F - avg μ C) + m / 1000000 * avg μ Y := by
    calc
      _ = ∑ i, (μ i * C i ^ 2 - 2 * m * (μ i * C i) + μ i * m ^ 2 +
          m / 200 * (μ i * F i - μ i * C i) + m / 1000000 * (μ i * Y i)) :=
        sum_congr rfl fun i _ => by unfold score; ring
      _ = _ := by
        simp only [avg, sum_add_distrib, sum_sub_distrib, ← mul_sum,
          ← sum_mul, mass, one_mul]
  rw [eq]
  have scal {x y : ℝ} (le : x ≤ y) := mul_le_mul_of_nonneg_left le hm'.le
  linarith only [hi, sq, scal lo, scal hi, scal extra, scal square, scal hm, hm']

private lemma score_bounds {m c f y : ℝ} (hm : 100000 ≤ m) (hc : c ≤ f) (hy : 0 ≤ y)
    (hs : score m c f y ≤ 0.000025 * m ^ 2) :
    0.99 * m ≤ f ∧ f ≤ 1.01 * m ∧ y ≤ 100 * f := by
  have mp : 0 < m := by linarith only [hm]
  have a := sq_nonneg (c - m)
  have b := mul_nonneg mp.le (sub_nonneg.mpr hc)
  have d := mul_nonneg mp.le hy
  unfold score at hs
  have dev : |c - m| ≤ 0.005 * m := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    linarith only [hs,b,d]
  have extra : f - c ≤ 0.005 * m := by
    apply le_of_mul_le_mul_left _ mp
    linarith only [hs,a,d]
  have upper : y ≤ 25 * m := by
    apply le_of_mul_le_mul_left _ mp
    linarith only [hs,a,b]
  obtain ⟨hl, hh⟩ := abs_le.mp dev
  exact ⟨by linarith only [hl,hc,mp], by linarith only [hh,extra],
    by linarith only [hl,hc,mp,upper]⟩

include h hn

/-- Simultaneously control the product and its square, using a single weighted
mean to choose a conjugator of positive mass. -/
theorem choose_on (Good : Ω → Prop)
    (prob : 0.9 ≤ ∑ i, if Good i then μ i else 0) (p : Perm α) (large : 100000 ≤ fixed p ^ 2 / n) :
    ∃ i, 0 < μ i ∧ Good i ∧
      0.99 * fixed p ^ 2 / n ≤ fixed (product p (g i)) ∧
      fixed (product p (g i)) ≤ 1.01 * fixed p ^ 2 / n ∧
      fixed ((product p (g i)) ^ 2) ≤ 100 * fixed (product p (g i)) := by
  let m := fixed p ^ 2 / n
  let S (i : Ω) := score m (common p (g i)) (fixed (product p (g i)))
    (fixed ((product p (g i)) ^ 2))
  obtain ⟨lo, hi⟩ := h.common_avg p
  have small : avg μ S < 0.00002 * m^2 :=
    avg_score h.mass large lo hi (h.common_second p) (h.fixed_avg hn p) (h.square_avg hn p)

  have success : ∃ i, 0 < μ i ∧ Good i ∧ S i ≤ 0.000025 * m^2 := by
    by_contra bad
    apply (not_le_of_gt small)
    calc
      _ ≤ (∑ i, if Good i then μ i else 0) * (0.000025 * m^2) := by
        linarith only [mul_le_mul_of_nonneg_right prob (sq_nonneg m),sq_nonneg m]
      _ ≤ _ := by
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        by_cases hgood : Good i
        · rw [ite_eq_left hgood]
          rcases (h.nonneg i).eq_or_lt with z | hi
          · simp [← z]
          · exact mul_le_mul_of_nonneg_left
              (le_of_not_ge (fun e => bad ⟨i, hi, hgood, e⟩)) hi.le
        rw [ite_eq_right hgood,zero_mul]
        apply mul_nonneg (h.nonneg i)
        have mp : 0 < m := by change 100000 ≤ m at large; linarith
        have dif := sub_nonneg.mpr (common_le p (g i))
        unfold S score
        have sqp : 0 ≤ fixed (product p (g i) ^ 2) := by unfold fixed; positivity
        positivity
  obtain ⟨i,hi,hg,hs⟩ := success
  refine ⟨i, hi, hg, ?_⟩
  rw [mul_div_assoc, mul_div_assoc]
  exact score_bounds large (common_le p (g i)) (by unfold fixed; positivity) hs

theorem choose (p : Perm α) (large : 100000 ≤ fixed p ^ 2 / n) :
    ∃ i, 0 < μ i ∧
      0.99 * fixed p ^ 2 / n ≤ fixed (product p (g i)) ∧
      fixed (product p (g i)) ≤ 1.01 * fixed p ^ 2 / n ∧
      fixed ((product p (g i)) ^ 2) ≤ 100 * fixed (product p (g i)) := by
  obtain ⟨i,hi,_,good⟩ := h.choose_on hn (fun _ => True) (by simp [h.mass]; norm_num) p large
  exact ⟨i,hi,good⟩

/-- The one-step input to `Six.NestSquare.reduce_log` follows from the four
marginals and a bound on the cost of each available conjugator. -/
theorem step {G : Subgroup (Perm α)} {D : Perm α → ℝ} {T R : ℝ}
    (cost : Six.NestPower.Cost G D)
    (support : ∀ i, 0 < μ i → g i ∈ G ∧ D (g i) ≤ R)
    (ht : 0 ≤ T) (large : 100000 ≤ T ^ 2 / n) :
    Step (fun p => p ∈ G) D T R := by
  intro p hp hlo _
  have big := large.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht hlo 2) hn.le)
  obtain ⟨i, hi, a, b, c⟩ := h.choose hn p big
  obtain ⟨hg, hd⟩ := support i hi
  have hg' := G.inv_mem hg
  have h₁ := G.mul_mem hg' hp
  have h₂ := G.mul_mem h₁ hg
  refine ⟨g i, G.mul_mem hp h₂, ?_, a, b, c⟩
  unfold product
  linarith only [hd, cost.inv hg, cost.mul hg' hp, cost.mul h₁ hg, cost.mul hp h₂]

end Opening
end Six.NestOpening
