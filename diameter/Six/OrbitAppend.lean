import Six.OrbitInject
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma

/-!
Appending fresh cycles in the exchange argument, paper.tex lines 507–511.
The set of forbidden starts is computed separately for each partial injection.
-/

namespace Six.OrbitAppend

open Six.OrbitInject

variable {α β : Type*} [Fintype α] [Fintype β] {m t : ℕ} {z : ℝ}
variable {p : Equiv.Perm α} {σ : Equiv.Perm β}

/-- The letters lying on a cycle of exact length m. -/
noncomputable def starts (σ : Equiv.Perm β) (m : ℕ) : Finset β :=
  Finset.univ.filter (fun b => Function.minimalPeriod σ b = m)

noncomputable def forbidden (σ : Equiv.Perm β) (m : ℕ) (a : α ↪ β) : Finset β := by
  classical
  exact Finset.univ.image (fun ix : Fin m × α => (σ ^ ix.1.val)⁻¹ (a ix.2))

noncomputable def fresh (σ : Equiv.Perm β) (m : ℕ) (a : α ↪ β) : Finset β := by
  classical
  exact starts σ m \ forbidden σ m a

omit [Fintype β] in
theorem card_forbidden_le (a : α ↪ β) :
    (forbidden σ m a).card ≤ m * Fintype.card α := by
  classical
  unfold forbidden
  exact Finset.card_image_le.trans (by simp)

theorem card_fresh_ge (a : α ↪ β) (ht : Fintype.card α ≤ t)
    (h : (m : ℝ) * t + z ≤ (starts σ m).card) : z ≤ (fresh σ m a).card := by
  classical
  have h₁ : ((starts σ m).card : ℝ) ≤ (fresh σ m a).card + ((forbidden σ m a).card : ℝ) := by
    unfold fresh
    exact_mod_cast Finset.card_le_card_sdiff_add_card
  have h₂ : ((forbidden σ m a).card : ℝ) ≤ (m : ℝ) * t := by
    exact_mod_cast (card_forbidden_le a).trans (Nat.mul_le_mul_left m ht)
  linarith

private theorem fresh_spec {x : β} {a : α ↪ β} (hx : x ∈ fresh σ m a) :
    Function.minimalPeriod σ x = m ∧ ∀ (i : Fin m) (d : α), (σ ^ i.val) x ≠ a d := by
  classical
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hx
  refine ⟨(Finset.mem_filter.mp h₁).2, ?_⟩
  intro i d he
  apply h₂
  unfold forbidden
  exact Finset.mem_image.mpr ⟨(i, d), Finset.mem_univ _, by
    change (σ ^ i.val)⁻¹ (a d) = x
    rw [← he]
    exact (σ ^ i.val).symm_apply_apply x⟩

/-- Every start avoiding the old images yields an extended embedding. -/
noncomputable def extend (a : α ↪ β) (x : ↥(fresh σ m a)) : α ⊕ Fin m ↪ β where
  toFun := Sum.elim a (fun i => (σ ^ i.val) x.val)
  inj' := by
    obtain ⟨hx, hdisj⟩ := fresh_spec x.property
    rintro (d | i) (e | j) he
    · exact congrArg Sum.inl (a.injective he)
    · exact (hdisj j d he.symm).elim
    · exact (hdisj i e he).elim
    · have hi : i.val < Function.minimalPeriod σ x.val := hx.symm ▸ i.isLt
      have hj : j.val < Function.minimalPeriod σ x.val := hx.symm ▸ j.isLt
      exact congrArg Sum.inr (Fin.ext
        ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp he))

variable [NeZero m]

def next (p : Equiv.Perm α) (m : ℕ) [NeZero m] : Equiv.Perm (α ⊕ Fin m) :=
  Equiv.sumCongr p (Equiv.addRight (1 : Fin m))

open scoped Fin.NatCast in
theorem extend_mem {a : α ↪ β} (ha : a ∈ copies p σ) (x : ↥(fresh σ m a)) :
    extend a x ∈ copies (next p m) σ := by
  apply mem_copies.mpr
  rintro (d | i)
  · exact mem_copies.mp ha d
  · change σ ((σ ^ i.val) x.val) = (σ ^ (i + 1).val) x.val
    have hv : (i + 1).val = (i.val + 1) % m := by
      rw [← Fin.val_natCast, Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]
    rw [← Equiv.Perm.mul_apply, ← pow_succ', hv]
    have hx := (fresh_spec x.property).1
    have hper : (σ ^ ((i.val + 1) % Function.minimalPeriod σ x.val)) x.val =
        (σ ^ (i.val + 1)) x.val := Function.iterate_mod_minimalPeriod_eq
    rw [hx] at hper
    exact hper.symm

theorem card_next_ge (p : Equiv.Perm α) (ht : Fintype.card α ≤ t)
    (h : (m : ℝ) * t + z ≤ (starts σ m).card) :
    (copies p σ).card * z ≤ ((copies (next p m) σ).card : ℝ) := by
  classical
  let extendAll : (Σ a : ↥(copies p σ), ↥(fresh σ m a.val)) → ↥(copies (next p m) σ) :=
    fun ax => ⟨extend ax.1.val ax.2, extend_mem ax.1.property ax.2⟩
  have hinj : Function.Injective extendAll := by
    rintro ⟨a, x⟩ ⟨b, y⟩ he
    have hab : a = b := by
      apply Subtype.ext
      ext d
      exact congrArg (fun w => w.val (Sum.inl d)) he
    subst b
    have hxy : x = y := by
      apply Subtype.ext
      have hh := congrArg (fun w => w.val (Sum.inr 0)) he
      change (σ ^ (0 : Fin m).val) x.val = (σ ^ (0 : Fin m).val) y.val at hh
      exact (σ ^ (0 : Fin m).val).injective hh
    subst y
    rfl
  have hcard := Fintype.card_le_of_injective extendAll hinj
  rw [Fintype.card_sigma, Fintype.card_coe] at hcard
  simp only [Fintype.card_coe] at hcard
  calc
    _ = ∑ _a : ↥(copies p σ), z := by simp
    _ ≤ ∑ a : ↥(copies p σ), ((fresh σ m a.val).card : ℝ) :=
      Finset.sum_le_sum (fun a _ => card_fresh_ge _ ht h)
    _ ≤ _ := by exact_mod_cast hcard

/-- A finite permutation together with its domain. Bundling the domain lets
the same construction add an arbitrary number of new, disjoint cycles. -/
structure Pattern where
  Sites : Type*
  finiteSites : Fintype Sites
  perm : Equiv.Perm Sites

attribute [instance] Pattern.finiteSites

def Pattern.append (q : Pattern) (m : ℕ) [NeZero m] : ℕ → Pattern
  | 0 => q
  | b + 1 => ⟨(q.append m b).Sites ⊕ Fin m, inferInstance, next (q.append m b).perm m⟩

theorem Pattern.card_append (q : Pattern) (b : ℕ) :
    Fintype.card (q.append m b).Sites = Fintype.card q.Sites + b * m := by
  induction b with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; rfl
  | succ b ih =>
    change Fintype.card ((q.append m b).Sites ⊕ Fin m) = _
    rw [Fintype.card_sum, ih, Fintype.card_fin, Nat.succ_mul, add_assoc]

/-- After appending b cycles to an injection, its count has grown by at
least z^b as long as the total size is at most t. -/
theorem card_append_ge (q : Pattern) {b : ℕ}
    (ht : Fintype.card q.Sites + b * m ≤ t) (hz : 0 ≤ z)
    (h : (m : ℝ) * t + z ≤ (starts σ m).card) :
    (copies q.perm σ).card * z ^ b ≤ ((copies (q.append m b).perm σ).card : ℝ) := by
  induction b with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ b ih =>
    rw [Nat.succ_mul] at ht
    have hprev : Fintype.card q.Sites + b * m ≤ t := by omega
    rw [pow_succ, ← mul_assoc]
    apply (mul_le_mul_of_nonneg_right (ih hprev) hz).trans
    have hcard : Fintype.card (q.append m b).Sites ≤ t := by
      rw [Pattern.card_append]
      exact hprev
    exact card_next_ge (q.append m b).perm hcard h

/-- Two ways to reduce the prescription. In the first we remove s cycles
of length m. In the second we delete c free cycles and append b cycles of
length m. Both resulting prescriptions have exactly t sites. -/
structure Exchange (p : Equiv.Perm α) (m s b c t h : ℕ) where
  rare : Pattern.{0}
  dense : Pattern.{0}
  rareSize : Fintype.card rare.Sites = t
  denseSize : Fintype.card dense.Sites + b * m = t
  keep : rare.Sites ↪ α
  keepEq : ∀ x, p (keep x) = keep (rare.perm x)
  small : Fin s → α
  smallCover : Covers p keep small
  smallPeriod : ∀ i, Function.minimalPeriod p (small i) = m
  retain : dense.Sites ↪ α
  retainEq : ∀ x, p (retain x) = retain (dense.perm x)
  free : Fin c → α
  freeCover : Covers p retain free
  len : Fin c → ℕ
  lenBounds : ∀ i, 0 < len i ∧ len i ≤ h
  freeReturn : ∀ i, (p ^ len i) (free i) = free i

variable {s b c h : ℕ} {A : ℝ}

/-- Pointwise dichotomy in line 511. The right hand prescriptions do not
depend on which of the two cases holds for the sample. -/
theorem Exchange.pointwise (E : Exchange p m s b c t h) (hz : 1 ≤ z)
    (hbal : A ^ c ≤ z ^ (b + s))
    (hfree : ((copies p σ).card : ℝ) ≤ (copies E.dense.perm σ).card * A ^ c) :
    ((copies p σ).card : ℝ) ≤
      ((copies E.rare.perm σ).card + ((copies (E.dense.append m b).perm σ).card : ℝ)) *
      (((m : ℝ) * t + 1) ^ s * z ^ s) := by
  have hz₀ : 0 ≤ z := by linarith
  rcases le_total ((starts σ m).card : ℝ) ((m : ℝ) * t + z) with hrare | hdense
  · have hdel : ((copies p σ).card : ℝ) ≤
        (copies E.rare.perm σ).card * ((starts σ m).card : ℝ) ^ s := by
      unfold starts
      exact_mod_cast card_delete_equal_cycles E.keepEq E.smallCover E.smallPeriod σ
    have hcost : ((starts σ m).card : ℝ) ≤ ((m : ℝ) * t + 1) * z := by
      rw [add_mul, one_mul]
      exact hrare.trans (add_le_add_left (le_mul_of_one_le_right (by positivity) hz) _)
    rw [← mul_pow]
    exact hdel.trans (mul_le_mul (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcost s) (by positivity) (by positivity))
  · have happ := card_append_ge E.dense E.denseSize.le hz₀ hdense
    have hcost : z ^ s ≤ ((m : ℝ) * t + 1) ^ s * z ^ s :=
      le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))
    rw [pow_add] at hbal
    refine hfree.trans ((mul_le_mul_of_nonneg_left hbal (Nat.cast_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul (happ.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
      hcost (by positivity) (by positivity)

variable {Ω : Type*} [Fintype Ω]

/-- A trace of a prescription for a finitely supported law of samples. -/
noncomputable def trace (w : Ω → ℝ) (Y : Ω → Equiv.Perm β) (p : Equiv.Perm α) : ℝ :=
  ∑ i, w i * (copies p (Y i)).card

/-- Averaging without conditioning on the number of starts. The constant
three obtained here suffices in place of four in line 509. -/
theorem Exchange.trace_of_free (E : Exchange p m s b c t h)
    {w : Ω → ℝ} {Y : Ω → Equiv.Perm β}
    (hw : ∀ i, 0 ≤ w i)
    (htrace : ∀ q : Pattern.{0}, Fintype.card q.Sites = t → trace w Y q.perm ≤ 3 / 2)
    (hz : 1 ≤ z) (hbal : A ^ c ≤ z ^ (b + s))
    (hfree : ∀ i, 0 < w i → ((copies p (Y i)).card : ℝ) ≤
      (copies E.dense.perm (Y i)).card * A ^ c) :
    trace w Y p ≤ 3 * (((m : ℝ) * t + 1) ^ s * z ^ s) := by
  have ha := htrace E.rare E.rareSize
  have hb := htrace (E.dense.append m b) ((E.dense.card_append b).trans E.denseSize)
  have hsum : trace w Y E.rare.perm + trace w Y (E.dense.append m b).perm ≤ 3 := by
    linarith
  have hz₀ : 0 ≤ z := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity))
  unfold trace
  rw [← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with hzero | hi
  · simp [← hzero]
  rw [← mul_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (E.pointwise hz hbal (hfree i hi)) hi.le

/-- Balance the cost of deleting c cycles with b+s new cycles, as in
z = n^(ρcm/h) with h = m(b+s) and A = n^ρ. -/
private theorem balance {b s c : ℕ} (hA : 1 ≤ A) (hbs : 0 < b + s) :
    1 ≤ A ^ ((c : ℝ) / ((b + s : ℕ) : ℝ)) ∧
      A ^ c ≤ (A ^ ((c : ℝ) / ((b + s : ℕ) : ℝ))) ^ (b + s) := by
  have hA₀ : 0 ≤ A := by linarith
  refine ⟨Real.one_le_rpow hA (by positivity), ?_⟩
  rw [← Real.rpow_mul_natCast hA₀, div_mul_cancel₀ _ (by positivity), Real.rpow_natCast]

/-- The successful exchange estimate (lines 505–511). -/
theorem Exchange.success [DecidableEq β] {g : Equiv.Perm α} (E : Exchange (g ^ 2) m s b c t h)
    {w : Ω → ℝ} {Y : Ω → Equiv.Perm β}
    (hw : ∀ i, 0 ≤ w i)
    (htrace : ∀ q : Pattern.{0}, Fintype.card q.Sites = t → trace w Y q.perm ≤ 3 / 2)
    (hA : 1 ≤ A) (hbs : 0 < b + s)
    (hcycles : ∀ j : ℕ, 0 < j → j ≤ m → ∃ x, Function.minimalPeriod g x = 2 * j)
    (hsize : (m + 1) * (2 * h) < 2 ^ m)
    (hfix : ∀ i, 0 < w i → ∀ k : ℕ, 0 < k → k ≤ h → ((Y i) ^ k) ^ 2 ≠ 1 →
      ((Finset.univ.filter fun x => ((Y i) ^ k) x = x).card : ℝ) ≤ A) :
    trace w Y (g ^ 2) ≤ 3 * (((m : ℝ) * t + 1) ^ s *
      (A ^ ((c : ℝ) / ((b + s : ℕ) : ℝ))) ^ s) := by
  obtain ⟨hz, hbal⟩ := balance (c := c) hA hbs
  apply E.trace_of_free hw htrace hz hbal
  intro i hi
  exact card_delete_free_cycles E.retainEq E.freeCover E.lenBounds E.freeReturn
    hcycles hsize (hfix i hi) (by linarith)

/-- The failure estimate (lines 519–523). Delete s singletons in the first
case and count each free start by the full alphabet in the second case. -/
theorem Exchange.failure [Nonempty β] (E : Exchange p 1 s b c t h)
    {w : Ω → ℝ} {Y : Ω → Equiv.Perm β}
    (hw : ∀ i, 0 ≤ w i)
    (htrace : ∀ q : Pattern.{0}, Fintype.card q.Sites = t → trace w Y q.perm ≤ 3 / 2)
    (hbs : 0 < b + s) :
    trace w Y p ≤ 3 * (((t : ℝ) + 1) ^ s *
      ((Fintype.card β : ℝ) ^ ((c : ℝ) / ((b + s : ℕ) : ℝ))) ^ s) := by
  have hA : 1 ≤ (Fintype.card β : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card β from Fintype.card_pos)
  obtain ⟨hz, hbal⟩ := balance (c := c) hA hbs
  have hfree (i) (_ : 0 < w i) : ((copies p (Y i)).card : ℝ) ≤
      (copies E.dense.perm (Y i)).card * (Fintype.card β : ℝ) ^ c := by
    have hdel := card_copies_le (σ := Y i) E.retainEq E.freeCover
      (fun _ => Finset.univ) (fun _ _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Finset.prod_const, Fintype.card_fin] at hdel
    exact_mod_cast hdel
  simpa only [Nat.cast_one, one_mul] using E.trace_of_free hw htrace hz hbal hfree

end Six.OrbitAppend
