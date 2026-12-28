import Six.NestDiagram

/-!
# Transfer under bounded exposure

Paper.tex lines 951–975. Disjoint cells can have different sets of exposed
coordinates. Every cell uses at most T assignments in each of the two
permutations. The comparison with independent uniform permutations applies
separately to the joint event and to the conditioning event.
-/

noncomputable section
open Classical Finset Equiv Babai.Alt

namespace Six.OrbitExpose
open Six.OrbitCount

variable {n T j k : ℕ} {B : Finset (A n)}

abbrev Pair (n : ℕ) := Perm (Fin n) × Perm (Fin n)

def mixed (μ : Babai.Law B) (P : Pair n → Prop) : ℝ :=
  event (NestDiagram.weights μ) (fun g => P (g.1.val, g.2.val))

def uniform (P : Pair n → Prop) : ℝ :=
  event (fun _ : Pair n => (Fintype.card (Pair n) : ℝ)⁻¹) P

def cell (x : Tuples n j) (y : Tuples n k) (u : Tuples n j × Tuples n k)
    (g : Pair n) : Prop := maps g.1 x u.1 ∧ maps g.2 y u.2

/-- Closing the assignment cells under finite disjoint unions allows
different coordinates in different branches of an exposure. -/
inductive Exposed {n : ℕ} (T : ℕ) : (Pair n → Prop) → Prop where
  | assignment {j k : ℕ} (x : Tuples n j) (y : Tuples n k) (u : Tuples n j × Tuples n k)
      (hj : j ≤ T) (hk : k ≤ T) : Exposed T (cell x y u)
  | partition {I : Type} {P : Pair n → Prop} (S : Finset I) (Q : I → Pair n → Prop)
      (cover : ∀ g, P g ↔ ∃ i ∈ S, Q i g)
      (unique : ∀ g i, i ∈ S → ∀ l, l ∈ S → Q i g → Q l g → i = l)
      (expose : ∀ i ∈ S, Exposed T (Q i)) : Exposed T P

variable {P Q : Pair n → Prop}

theorem Exposed.of_coords (x : Tuples n j) (y : Tuples n k) (hj : j ≤ T) (hk : k ≤ T)
    (h : ∀ g g' : Pair n, (∀ i, g.1 (x i) = g'.1 (x i)) →
      (∀ i, g.2 (y i) = g'.2 (y i)) → P g → P g') : Exposed T P := by
  let S := univ.filter (fun u => ∃ g, P g ∧ cell x y u g)
  refine .partition S (cell x y) ?_ ?_ (fun u _ => .assignment x y u hj hk)
  · intro g
    constructor
    · intro hg
      let u := (x.trans g.1.toEmbedding, y.trans g.2.toEmbedding)
      have hu : cell x y u g := ⟨fun _ => rfl, fun _ => rfl⟩
      exact ⟨u, mem_filter.mpr ⟨mem_univ _, g, hg, hu⟩, hu⟩
    · rintro ⟨u, hu, hg⟩
      obtain ⟨g', hp, hg'⟩ := (mem_filter.mp hu).2
      exact h g' g (fun i => (hg'.1 i).trans (hg.1 i).symm)
        (fun i => (hg'.2 i).trans (hg.2 i).symm) hp
  · intro g i _ l _ hi hl
    exact Prod.ext (Function.Embedding.ext (fun v => (hi.1 v).symm.trans (hl.1 v)))
      (Function.Embedding.ext (fun v => (hi.2 v).symm.trans (hl.2 v)))

private theorem event_partition {V : Type} {I : Type*} [Fintype V] (w : V → ℝ)
    (P : V → Prop) (S : Finset I) (Q : I → V → Prop)
    (cover : ∀ g, P g ↔ ∃ i ∈ S, Q i g)
    (unique : ∀ g i, i ∈ S → ∀ l, l ∈ S → Q i g → Q l g → i = l) :
    event w P = ∑ i ∈ S, event w (Q i) := by
  unfold event
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun g _ => ?_
  by_cases hp : P g
  · obtain ⟨i,hi,hg⟩ := (cover g).mp hp
    rw [ite_eq_left hp, sum_eq_single_of_mem i hi, ite_eq_left hg]
    intro l hl hne
    exact ite_eq_right (fun h => hne (unique g l hl i hi h hg))
  · rw [ite_eq_right hp]
    exact (sum_eq_zero fun i hi => ite_eq_right fun h => hp ((cover g).mpr ⟨i, hi, h⟩)).symm

/-- Exact joint assignment probability for independent uniform permutations. -/
theorem uniform_cell (x : Tuples n j) (y : Tuples n k) (u : Tuples n j × Tuples n k)
    (hj : j + 2 ≤ n) (hk : k + 2 ≤ n) :
    uniform (cell x y u) = (n.descFactorial j : ℝ)⁻¹ * (n.descFactorial k : ℝ)⁻¹ := by
  have eq (v : Tuples n j × Tuples n k) : uniform (cell x y v) = uniform (cell x y u) := by
    obtain ⟨a, ha⟩ := @MulAction.exists_smul_eq (A n) (Tuples n j) _ (transitive hj) v.1 u.1
    obtain ⟨b, hb⟩ := @MulAction.exists_smul_eq (A n) (Tuples n k) _ (transitive hk) v.2 u.2
    unfold uniform event
    apply Fintype.sum_equiv (Equiv.mulLeft (a.val, b.val))
    intro g
    have hh : cell x y ((a • v.1), (b • v.2)) ((a.val, b.val) * g) ↔ cell x y v g := by
      change ((∀ i, a.val (g.1 (x i)) = a.val (v.1 i)) ∧
        (∀ i, b.val (g.2 (y i)) = b.val (v.2 i))) ↔ _
      simp only [a.val.injective.eq_iff, b.val.injective.eq_iff, cell, maps]
    rw [ha, hb] at hh
    simp only [Equiv.coe_mulLeft, hh]
  have hall : uniform (fun _ : Pair n => True) = 1 := by
    have hpos : 0 < (Fintype.card (Pair n) : ℝ) := by positivity
    simp only [uniform, event, ite_true, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hpos.ne'
  have mass : uniform (fun _ : Pair n => True) = ∑ v, uniform (cell x y v) := by
    unfold uniform
    refine event_partition _ _ univ (cell x y) ?_ ?_
    · exact fun g => ⟨fun _ => ⟨(x.trans g.1.toEmbedding, y.trans g.2.toEmbedding),
        mem_univ _, fun _ => rfl, fun _ => rfl⟩, fun _ => trivial⟩
    · intro g i _ l _ hi hl
      exact Prod.ext (Function.Embedding.ext (fun v => (hi.1 v).symm.trans (hl.1 v)))
        (Function.Embedding.ext (fun v => (hi.2 v).symm.trans (hl.2 v)))
  rw [hall] at mass
  simp_rw [eq] at mass
  rw [sum_const, card_univ, Fintype.card_prod, tuple_card, tuple_card, nsmul_eq_mul,
    Nat.cast_mul] at mass
  have hp : 0 < (n.descFactorial j : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hq : 0 < (n.descFactorial k : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  apply mul_left_cancel₀ (mul_pos hp hq).ne'
  rw [← mass]
  field_simp

/-- Relative error on each event. Both permutations may be exposed adaptively. -/
theorem transfer (μ : Babai.Law B) (hn : T + 2 ≤ n)
    (hmix : μ.Mixes (Tuples n T) (n:ℝ)⁻¹) (hP : Exposed T P) :
    (1 - (n:ℝ)⁻¹)^2 * uniform P ≤ mixed μ P ∧
    mixed μ P ≤ (1 + (n:ℝ)⁻¹)^2 * uniform P := by
  induction hP with
  | assignment x y u hj hk =>
    have h₁ := OrbitStart.mix_event μ hn hmix hj x u.1
    have h₂ := OrbitStart.mix_event μ hn hmix hk y u.2
    have hu : 0 ≤ 1 - (n:ℝ)⁻¹ := sub_nonneg.mpr
      (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (by omega)))
    have he : mixed μ (cell x y u) = _ :=
      NestDiagram.independent μ (fun g => maps g.val x u.1) (fun g => maps g.val y u.2)
    rw [he, uniform_cell x y u (by omega) (by omega)]
    have hlo := mul_le_mul h₁.1 h₂.1 (by positivity) (le_trans (by positivity) h₁.1)
    have hhi := mul_le_mul h₁.2 h₂.2 (le_trans (by positivity) h₂.1) (by positivity)
    constructor
    · refine le_trans ?_ hlo
      simp only [div_eq_mul_inv]
      exact le_of_eq (by ring)
    · refine hhi.trans ?_
      simp only [div_eq_mul_inv]
      exact le_of_eq (by ring)
  | @partition I P S F cover unique _ ih =>
    have hu : uniform P = ∑ i ∈ S, uniform (F i) :=
      event_partition _ _ S F cover unique
    have hm : mixed μ P = ∑ i ∈ S, mixed μ (F i) :=
      event_partition (NestDiagram.weights μ) (fun g => P (g.1.val, g.2.val)) S
        (fun i g => F i (g.1.val, g.2.val)) (fun g => cover (g.1.val, g.2.val))
        (fun g => unique (g.1.val, g.2.val))
    rw [hu, hm, mul_sum, mul_sum]
    exact ⟨sum_le_sum fun i hi => (ih i hi).1, sum_le_sum fun i hi => (ih i hi).2⟩

/-- Conditioning can be done by cross multiplication, even for events of
zero mass. P is the joint event and Q is the conditioning event. -/
theorem conditional (μ : Babai.Law B) (hn : T + 2 ≤ n)
    (hmix : μ.Mixes (Tuples n T) (n:ℝ)⁻¹) (hP : Exposed T P) (hQ : Exposed T Q)
    {c : ℝ} (hc : 0 ≤ c) (h : uniform P ≤ c * uniform Q) :
    (1 - (n:ℝ)⁻¹)^2 * mixed μ P ≤ (1 + (n:ℝ)⁻¹)^2 * c * mixed μ Q := by
  have hp := (transfer μ hn hmix hP).2
  have hq := (transfer μ hn hmix hQ).1
  calc
    _ ≤ (1 - (n:ℝ)⁻¹)^2 * ((1 + (n:ℝ)⁻¹)^2 * (c * uniform Q)) :=
      mul_le_mul_of_nonneg_left
        (hp.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))) (sq_nonneg _)
    _ = (1 + (n:ℝ)⁻¹)^2 * c * ((1 - (n:ℝ)⁻¹)^2 * uniform Q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)

/-- The corresponding lower estimate uses the opposite sides of both errors. -/
theorem conditional_lower (μ : Babai.Law B) (hn : T + 2 ≤ n)
    (hmix : μ.Mixes (Tuples n T) (n:ℝ)⁻¹) (hP : Exposed T P) (hQ : Exposed T Q)
    {c : ℝ} (hc : 0 ≤ c) (h : c * uniform Q ≤ uniform P) :
    (1 - (n:ℝ)⁻¹)^2 * c * mixed μ Q ≤ (1 + (n:ℝ)⁻¹)^2 * mixed μ P := by
  have hp := (transfer μ hn hmix hP).1
  have hq := (transfer μ hn hmix hQ).2
  calc
    _ ≤ (1 - (n:ℝ)⁻¹)^2 * c * ((1 + (n:ℝ)⁻¹)^2 * uniform Q) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (1 + (n:ℝ)⁻¹)^2 * ((1 - (n:ℝ)⁻¹)^2 * (c * uniform Q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans hp) (sq_nonneg _)

theorem Exposed.of_sets (X Y : Finset (Fin n)) (hx : X.card ≤ T) (hy : Y.card ≤ T)
    (h : ∀ g g' : Pair n, (∀ v ∈ X, g.1 v = g'.1 v) →
      (∀ v ∈ Y, g.2 v = g'.2 v) → P g → P g') : Exposed T P := by
  let x : Tuples n X.card := X.equivFin.symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩
  let y : Tuples n Y.card := Y.equivFin.symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩
  apply Exposed.of_coords x y hx hy
  intro g g' hg hg'
  apply h
  · intro v hv
    simpa [x] using hg (X.equivFin ⟨v, hv⟩)
  · intro v hv
    simpa [y] using hg' (Y.equivFin ⟨v, hv⟩)

theorem Exposed.congr (hP : Exposed T P) (h : ∀ g, P g ↔ Q g) : Exposed T Q :=
  (show P = Q from funext fun g => propext (h g)) ▸ hP

theorem Exposed.mono (hP : Exposed j P) (hj : j ≤ T) : Exposed T P := by
  induction hP with
  | assignment x y u hx hy => exact .assignment x y u (hx.trans hj) (hy.trans hj)
  | partition S F cover uniq _ ih => exact .partition S F cover uniq ih

theorem Exposed.inter (hP : Exposed j P) (hQ : Exposed k Q) :
    Exposed (j+k) (fun g => P g ∧ Q g) := by
  induction hP with
  | @partition I P S F cover uniq _ ih =>
    refine .partition S (fun i g => F i g ∧ Q g) ?_ ?_ ih
    · intro g
      simp only [cover]
      exact ⟨fun ⟨⟨i, hi, hf⟩, hq⟩ => ⟨i, hi, hf, hq⟩,
        fun ⟨i, hi, hf, hq⟩ => ⟨⟨i, hi, hf⟩, hq⟩⟩
    · exact fun g i hi l hl hp hq => uniq g i hi l hl hp.1 hq.1
  | assignment x y u hx hy =>
    induction hQ with
    | @partition I Q S F cover uniq _ ih =>
      refine .partition S (fun i g => cell x y u g ∧ F i g) ?_ ?_ ih
      · intro g
        simp only [cover]
        exact ⟨fun ⟨hp, ⟨i, hi, hf⟩⟩ => ⟨i, hi, hp, hf⟩,
          fun ⟨i, hi, hp, hf⟩ => ⟨hp, ⟨i, hi, hf⟩⟩⟩
      · exact fun g i hi l hl hp hq => uniq g i hi l hl hp.2 hq.2
    | assignment x' y' v hx' hy' =>
      refine .of_sets ((univ.map x) ∪ (univ.map x')) ((univ.map y) ∪ (univ.map y')) ?_ ?_ ?_
      · exact (card_union_le _ _).trans (by simpa using Nat.add_le_add hx hx')
      · exact (card_union_le _ _).trans (by simpa using Nat.add_le_add hy hy')
      · intro g g' hg hg' hp
        exact ⟨⟨fun i => (hg _ (mem_union_left _ (mem_map_of_mem x (mem_univ i)))).symm.trans (hp.1.1 i),
          fun i => (hg' _ (mem_union_left _ (mem_map_of_mem y (mem_univ i)))).symm.trans (hp.1.2 i)⟩,
          ⟨fun i => (hg _ (mem_union_right _ (mem_map_of_mem x' (mem_univ i)))).symm.trans (hp.2.1 i),
          fun i => (hg' _ (mem_union_right _ (mem_map_of_mem y' (mem_univ i)))).symm.trans (hp.2.2 i)⟩⟩

/-- A disjoint family of sufficient assignment cells gives a lower bound
even if some successful pairs are absent from the family. -/
theorem uniform_lower {I : Type*} [Fintype I]
    (P : Pair n → Prop) (p : I → Tuples n k) (u : I → Tuples n k × Tuples n k)
    (cover : ∀ g i, cell (p i) (p i) (u i) g → P g)
    (unique : ∀ g i j, cell (p i) (p i) (u i) g → cell (p j) (p j) (u j) g → i = j)
    (hk : k + 2 ≤ n) :
    (Fintype.card I : ℝ) * (n.descFactorial k : ℝ)⁻¹ * (n.descFactorial k : ℝ)⁻¹ ≤
      uniform P := by
  let H := fun g => ∃ i : I, cell (p i) (p i) (u i) g
  have h : uniform H = ∑ i, uniform (cell (p i) (p i) (u i)) := by
    unfold uniform
    exact event_partition _ H univ (fun i => cell (p i) (p i) (u i))
      (by simp [H]) (fun g i _ j _ => unique g i j)
  simp_rw [fun i => uniform_cell (p i) (p i) (u i) hk hk] at h
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at h
  rw [← h]
  refine sum_le_sum fun g _ => ?_
  by_cases hg : H g
  · obtain ⟨i,hi⟩ := hg
    exact le_of_eq (by rw [ite_eq_left (show H g from ⟨i,hi⟩), ite_eq_left (cover g i hi)])
  · rw [ite_eq_right hg]
    split <;> positivity

/-- A forward or inverse query in one permutation. -/
def read (rev : Bool) (x : Fin n) (p : Perm (Fin n)) : Fin n :=
  if rev then p⁻¹ x else p x

/-- The queried coordinate of a forward map is known after a reply, even
when asking for the inverse. -/
private theorem read_congr {x y : Fin n} {rev : Bool} {p q : Perm (Fin n)}
    (he : p (if rev then y else x) = q (if rev then y else x))
    (hy : read rev x p = y) : read rev x q = y := by
  cases rev
  · exact he.symm.trans hy
  · change p y = q y at he
    exact q.symm_apply_eq.mpr ((p.symm_apply_eq.mp hy).trans he)

/-- Each branch has two separate query budgets. The continuation can depend
arbitrarily on the answer and may repeat a previous query. -/
inductive Decision (n : ℕ) : ℕ → ℕ → Type where
  | leaf {a b : ℕ} (accept : Prop) : Decision n a b
  | first {a b : ℕ} (rev : Bool) (x : Fin n) (next : Fin n → Decision n a b) :
      Decision n (a+1) b
  | second {a b : ℕ} (rev : Bool) (x : Fin n) (next : Fin n → Decision n a b) :
      Decision n a (b+1)

def Decision.accept : {a b : ℕ} → Decision n a b → Pair n → Prop
  | _, _, .leaf p, _ => p
  | _, _, .first rev x next, g => (next (read rev x g.1)).accept g
  | _, _, .second rev x next, g => (next (read rev x g.2)).accept g

private theorem branch (ask : Pair n → Fin n) (F : Fin n → Pair n → Prop)
    (h : ∀ y, Exposed T (fun g => (P g ∧ ask g = y) ∧ F y g)) :
    Exposed T (fun g => P g ∧ F (ask g) g) := by
  refine .partition univ (fun y g => (P g ∧ ask g = y) ∧ F y g) ?_ ?_ (fun y _ => h y)
  · intro g
    exact ⟨fun ⟨hp, hf⟩ => ⟨ask g, mem_univ _, ⟨hp, rfl⟩, hf⟩,
      fun ⟨_, _, ⟨hp, eq⟩, hf⟩ => ⟨hp, eq.symm ▸ hf⟩⟩
  · exact fun _ _ _ _ _ hi hj => hi.1.2.symm.trans hj.1.2

private theorem Decision.history (d : Decision n j k) (X Y : Finset (Fin n))
    (hx : X.card + j ≤ T) (hy : Y.card + k ≤ T)
    (h : ∀ g g' : Pair n, (∀ v ∈ X, g.1 v = g'.1 v) →
      (∀ v ∈ Y, g.2 v = g'.2 v) → P g → P g') :
    Exposed T (fun g => P g ∧ d.accept g) := by
  induction d generalizing X Y P with
  | leaf a =>
    apply Exposed.of_sets X Y (by omega) (by omega)
    exact fun g g' hg hg' hp => ⟨h g g' hg hg' hp.1, hp.2⟩
  | first rev x next ih =>
    apply branch (fun g => read rev x g.1) (fun y => (next y).accept)
    intro y
    let v := if rev then y else x
    apply ih y (insert v X) Y (by have := card_insert_le v X; omega) hy
    intro g g' hg hg' hp
    exact ⟨h g g' (fun z hz => hg z (mem_insert_of_mem hz)) hg' hp.1,
      read_congr (hg v (mem_insert_self _ _)) hp.2⟩
  | second rev x next ih =>
    apply branch (fun g => read rev x g.2) (fun y => (next y).accept)
    intro y
    let v := if rev then y else x
    apply ih y X (insert v Y) hx (by have := card_insert_le v Y; omega)
    intro g g' hg hg' hp
    exact ⟨h g g' hg (fun z hz => hg' z (mem_insert_of_mem hz)) hp.1,
      read_congr (hg' v (mem_insert_self _ _)) hp.2⟩

/-- An adaptive tree satisfying the two query limits has the same transfer
factor as a single nonadaptive assignment, even for inverse queries. -/
theorem Decision.exposed (d : Decision n j k) (hj : j ≤ T) (hk : k ≤ T) :
    Exposed T d.accept := by
  apply (d.history (P := fun _ => True) ∅ ∅ (by simpa using hj) (by simpa using hk)
    (fun _ _ _ _ _ => trivial)).congr
  simp

/-- An assignment cover can overlap when it is used for an upper bound. -/
theorem uniform_upper {I : Type*} [Fintype I]
    (P : Pair n → Prop) (p : I → Tuples n k) (u : I → Tuples n k × Tuples n k)
    (cover : ∀ g, P g → ∃ i, cell (p i) (p i) (u i) g) (hk : k + 2 ≤ n) :
    uniform P ≤ (Fintype.card I : ℝ) * (n.descFactorial k : ℝ)⁻¹ * (n.descFactorial k : ℝ)⁻¹ := by
  have h : uniform P ≤ ∑ i, uniform (cell (p i) (p i) (u i)) := by
    unfold uniform event
    rw [sum_comm (s := (univ : Finset I))]
    refine sum_le_sum fun g _ => ?_
    by_cases hg : P g
    · obtain ⟨i, hi⟩ := cover g hg
      rw [ite_eq_left hg]
      refine le_trans ?_ (single_le_sum (fun i _ => by split <;> positivity) (mem_univ i))
      rw [ite_eq_left hi]
    · rw [ite_eq_right hg]
      exact sum_nonneg fun _ _ => by split <;> positivity
  simp_rw [fun i => uniform_cell (p i) (p i) (u i) hk hk] at h
  rwa [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc] at h

end Six.OrbitExpose
