import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Word balls, doubling and graph distance

These elementary sections are drawn from Vtlean. There is no import of
the growth theorem, its representation theory or its non-VN applications.
-/

noncomputable section -- Vtlean / Target
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u
variable {G : Type u} [Group G]

/-- The symmetric alphabet, including identity as padding. -/
def alphabet (S : Finset G) : Finset G := by
  classical
  exact insert 1 (S ∪ S⁻¹)

/-- The finite ball formed from words of length at most a real radius. -/
def ball (S : Finset G) (R : ℝ) : Finset G := by
  classical
  exact (alphabet S) ^ ⌊R⌋₊

end Vtlean.NonVN
end

noncomputable section -- Vtlean / WordBall
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {S T : Finset G} {R r : ℝ} {x y : G}

@[simp] theorem mem_alphabet :
    x ∈ alphabet S ↔ x = 1 ∨ x ∈ S ∨ x⁻¹ ∈ S := by
  classical
  simp only [alphabet, Finset.mem_insert, Finset.mem_union, Finset.mem_inv']

@[simp] theorem one_alphabet (S : Finset G) : 1 ∈ alphabet S :=
  mem_alphabet.mpr (Or.inl rfl)

theorem letters (hx : x ∈ S) : x ∈ alphabet S :=
  mem_alphabet.mpr (.inr (.inl hx))

@[simp] theorem inv_alphabet : x⁻¹ ∈ alphabet S ↔ x ∈ alphabet S := by
  simp only [mem_alphabet, inv_eq_one, inv_inv]
  tauto

@[simp] theorem one_ball (S : Finset G) (R : ℝ) : 1 ∈ ball S R := by
  classical
  exact Finset.one_mem_pow (one_alphabet S)

theorem card_pos (S : Finset G) (R : ℝ) : (0 : ℝ) < (ball S R).card :=
  Nat.cast_pos.mpr <| Finset.card_pos.mpr ⟨1, one_ball S R⟩

theorem ball_mono (h : r ≤ R) : ball S r ⊆ ball S R := by
  classical
  exact Finset.pow_subset_pow_right (one_alphabet S) (Nat.floor_mono h)

theorem alphabet_mono (h : S ⊆ T) : alphabet S ⊆ alphabet T := by
  intro a ha
  rcases mem_alphabet.mp ha with rfl | ha | ha
  · exact one_alphabet _
  · exact letters (h ha)
  · exact mem_alphabet.mpr (.inr (.inr (h ha)))

theorem ball_mono_set (h : S ⊆ T) : ball S R ⊆ ball T R := by
  classical
  exact Finset.pow_subset_pow_left (alphabet_mono h)

theorem subset_ball (hR : 1 ≤ R) : S ⊆ ball S R := by
  classical
  exact fun _ hx => Finset.subset_pow (one_alphabet S)
    (Nat.ne_of_gt ((Nat.le_floor_iff (by linarith : 0 ≤ R)).mpr (by simpa))) (letters hx)

theorem mem_ball_mul (hr : 0 ≤ r) (hR : 0 ≤ R) (hx : x ∈ ball S r)
    (hy : y ∈ ball S R) : x * y ∈ ball S (r + R) := by
  classical
  have h : ⌊r⌋₊ + ⌊R⌋₊ ≤ ⌊r + R⌋₊ :=
    (Nat.le_floor_iff (add_nonneg hr hR)).mpr (by
      rw [Nat.cast_add]
      exact add_le_add (Nat.floor_le hr) (Nat.floor_le hR))
  apply Finset.pow_subset_pow_right (one_alphabet S) h
  rw [pow_add]
  exact Finset.mul_mem_mul hx hy

theorem mem_ball_pow {n : ℕ} (hr : 0 ≤ r) (hx : x ∈ ball S r) :
    x ^ n ∈ ball S ((n : ℝ) * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mem_ball_mul (by positivity) hr ih hx

private theorem pow_words (S : Finset G) (n : ℕ) (x : G) :
    x ∈ ball S n ↔ ∃ w : List G,
      (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧ w.length ≤ n ∧ w.prod = x := by
  classical
  simp only [ball, Nat.floor_natCast]
  induction n generalizing x with
  | zero =>
    simp [Finset.mem_one, eq_comm]
  | succ n ih =>
    rw [pow_succ', Finset.mem_mul]
    constructor
    · rintro ⟨g,hg,y,hy,rfl⟩
      obtain ⟨w,hw,hn,rfl⟩ := (ih y).mp hy
      rcases mem_alphabet.mp hg with rfl | h
      · exact ⟨w,hw,hn.trans (Nat.le_succ _), by simp⟩
      · exact ⟨g::w, by simpa only [List.forall_mem_cons] using And.intro h hw,
          Nat.succ_le_succ hn, rfl⟩
    · rintro ⟨w,hw,hn,rfl⟩
      cases w with
      | nil => exact ⟨1, one_alphabet _, 1, Finset.one_mem_pow (one_alphabet _), one_mul _⟩
      | cons g w =>
        rw [List.forall_mem_cons] at hw
        exact ⟨g,mem_alphabet.mpr (.inr hw.1),w.prod,
          (ih _).mpr ⟨w,hw.2,Nat.le_of_succ_le_succ hn,rfl⟩,rfl⟩

/-- Identity padding and the floor give exactly the unpadded words in S and its
inverses, with the same quantifiers as the September OuterScale.wordBall. -/
theorem mem_ball_iff (hR : 0 ≤ R) :
    x ∈ ball S R ↔ ∃ w : List G,
      (∀ g ∈ w, g ∈ S ∨ g⁻¹ ∈ S) ∧ (w.length : ℝ) ≤ R ∧ w.prod = x := by
  have h := pow_words S ⌊R⌋₊ x
  simpa only [ball, Nat.floor_natCast, Nat.le_floor_iff hR] using h

theorem mem_ball_inv (hx : x ∈ ball S r) : x⁻¹ ∈ ball S r := by
  classical
  suffices h : ∀ (n : ℕ) (z : G), z ∈ alphabet S ^ n → z⁻¹ ∈ alphabet S ^ n from
    h _ _ hx
  intro n
  induction n with
  | zero => simp [Finset.mem_one]
  | succ n ih =>
    intro z hz
    rw [pow_succ, Finset.mem_mul] at hz
    obtain ⟨a,ha,b,hb,rfl⟩ := hz
    rw [mul_inv_rev, pow_succ']
    exact Finset.mul_mem_mul (inv_alphabet.mpr hb) (ih a ha)

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Transport
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {S : Finset G} {T : Finset H} {R r : ℝ}

/-- Finite image of a marking, with no global decidability assumption. -/
def markImage (f : G →* H) (S : Finset G) : Finset H := by
  classical
  exact S.image f

@[simp] theorem mem_markImage (f : G →* H) (y : H) :
    y ∈ markImage f S ↔ ∃ x ∈ S, f x = y := by
  classical
  exact Finset.mem_image

/-- Changing generators costs the product of the two *real* radii,
including the cases when one of them is less than one. -/
theorem transport (f : G →* H) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (h : ∀ x ∈ S, f x ∈ ball T r) {z : G} (hz : z ∈ ball S R) :
    f z ∈ ball T (r * R) := by
  obtain ⟨w,hw,hl,rfl⟩ := (mem_ball_iff hR).mp hz
  apply ball_mono (mul_le_mul_of_nonneg_left hl hr)
  clear hl hz
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [List.forall_mem_cons] at hw
    have hx : f x ∈ ball T r := by
      rcases hw.1 with hx | hx
      · exact h x hx
      · simpa using mem_ball_inv (h _ hx)
    rw [List.prod_cons, map_mul, List.length_cons, Nat.cast_succ, mul_add, mul_one, add_comm]
    exact mem_ball_mul hr (by positivity) hx (ih hw.2)

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Shrink
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {S T : Finset G} {R V : ℝ}

/-- Symmetric alphabet without loops. We use it only as a marking. -/
def symmMark (S : Finset G) : Finset G := by
  classical
  exact (S ∪ S⁻¹).erase 1

@[simp] theorem mem_symmMark {x : G} :
    x ∈ symmMark S ↔ x ≠ 1 ∧ (x ∈ S ∨ x⁻¹ ∈ S) := by
  classical
  simp only [symmMark, Finset.mem_erase, Finset.mem_union, Finset.mem_inv']

theorem symmMark_eq (S : Finset G) : alphabet (symmMark S) = alphabet S := by
  ext x
  simp only [mem_alphabet, mem_symmMark, inv_inv]
  tauto

theorem symmMark_inv (S : Finset G) : ∀ x ∈ symmMark S, x⁻¹ ∈ symmMark S := by
  intro x hx
  simp only [mem_symmMark, inv_ne_one, inv_inv] at *
  exact ⟨hx.1,hx.2.symm⟩

theorem symmMark_gen (hS : Subgroup.closure (S : Set G) = ⊤) :
    Subgroup.closure (symmMark S : Set G) = ⊤ := by
  apply top_unique
  rw [← hS, Subgroup.closure_le]
  intro x hx
  by_cases he : x = 1
  · exact he.symm ▸ (Subgroup.closure (symmMark S : Set G)).one_mem
  · exact Subgroup.subset_closure (mem_symmMark.mpr ⟨he,.inl hx⟩)

theorem symmMark_card (S : Finset G) : (symmMark S).card ≤ 2 * S.card := by
  classical
  unfold symmMark
  refine (Finset.card_erase_le.trans (Finset.card_union_le _ _)).trans ?_
  rw [Finset.card_inv,two_mul]

theorem symmMark_ball (S : Finset G) (r : ℝ) : ball (symmMark S) r = ball S r := by
  simp only [ball, symmMark_eq]

theorem half_le_log_two : 1/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Reduction
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {S T : Finset G} {k : ℕ} {x V C c W : ℝ}

def volume (S : Finset G) (R : ℝ) := log ((ball S R).card : ℝ)

theorem volume_nonneg (S : Finset G) (R : ℝ) : 0 ≤ volume S R := by
  apply Real.log_nonneg
  exact_mod_cast (show 1 ≤ (ball S R).card from Finset.card_pos.mpr ⟨1,one_ball _ _⟩)

theorem volume_le {r R : ℝ} (h : ball S r ⊆ ball T R) :
    volume S r ≤ volume T R :=
  Real.log_le_log (card_pos _ _) (Nat.cast_le.mpr (Finset.card_le_card h))

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Window
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {C V x W : ℝ} {k : ℕ}

def countStep (V : ℝ) := ⌈2*V⌉₊ + 1

theorem countStep_le (hV : 0 ≤ V) : (countStep V : ℝ) ≤ 2*V+2 := by
  unfold countStep
  rw [Nat.cast_succ]
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*V)]

theorem countStep_volume {S : Finset G} (hV : volume S (exp x) ≤ V) :
    (ball S (exp x)).card < 2^countStep V := by
  have hn : 2*V < (countStep V : ℝ) := by
    unfold countStep
    rw [Nat.cast_succ]
    linarith [Nat.le_ceil (2*V)]
  have h : log ((ball S (exp x)).card : ℝ) < log ((2:ℝ)^countStep V) := by
    rw [Real.log_pow]
    unfold volume at hV
    nlinarith [mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) (countStep V))]
  exact_mod_cast (Real.log_lt_log_iff (card_pos _ _) (by positivity)).mp h

end Vtlean.NonVN
end

noncomputable section -- Vtlean / CutoffRadius
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {C x V w : ℝ} {k : ℕ} {S : Finset G}

/-- The radius increment is real. There is no extra cost for rounding. -/
theorem small_doubling (hv : volume S (exp x) ≤ V)
    (hw : 0 < w) (hw' : countStep V*(2*w) ≤ exp x) :
    ∃ R : ℝ, 0 ≤ R ∧ R+2*w ≤ countStep V*(2*w) ∧
      ((ball S (R+2*w)).card : ℝ) ≤ 2*((ball S R).card : ℝ) := by
  by_contra! hn
  have hlow (i : ℕ) (hi : i ≤ countStep V) :
      (2:ℝ)^i ≤ ((ball S ((i:ℝ)*(2*w))).card : ℝ) := by
    induction i with
    | zero =>
      simpa only [pow_zero] using (show (1:ℝ) ≤ (ball S ((↑(0:ℕ):ℝ)*(2*w))).card by
        exact_mod_cast Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,pow_succ']
      apply le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
      apply le_of_lt
      apply hn _ (by positivity)
      have hs : (i:ℝ)+1 ≤ countStep V := by exact_mod_cast hi
      nlinarith [mul_le_mul_of_nonneg_right hs hw.le]
  have hbad := (hlow _ le_rfl).trans (Nat.cast_le.mpr (Finset.card_le_card (ball_mono hw')))
  exact (countStep_volume hv).not_ge (by exact_mod_cast hbad)

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Cayley
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- The reduction always supplies a marking of this form. -/
structure Marking (S : Finset G) : Prop where
  gen : Subgroup.closure (S : Set G) = ⊤
  symm : ∀ s ∈ S, s⁻¹ ∈ S
  no_one : 1 ∉ S
  ne : S.Nonempty

namespace Marking
variable {S : Finset G} (h : Marking S)

abbrev cayley (S : Finset G) := SimpleGraph.mulCayley (S : Set G)

include h

theorem adj (x y : G) : (cayley S).Adj x y ↔ x⁻¹*y ∈ S := by
  rw [cayley,SimpleGraph.mulCayley_adj]
  constructor
  · rintro ⟨_,ha|hb⟩
    · exact ha
    · simpa using h.symm _ hb
  · intro hu
    exact ⟨fun he => h.no_one (by simpa [he] using hu),.inl hu⟩

theorem edge (x : G) {t : G} (ht : t ∈ S) : (cayley S).Adj x (x*t) := by
  rw [h.adj,inv_mul_cancel_left]
  exact ht

theorem connected : (cayley S).Connected := by
  constructor
  intro x y
  suffices ∀ t ∈ Subgroup.closure (S : Set G), (cayley S).Reachable x (x*t) by
    simpa using this (x⁻¹*y) (by rw [h.gen]; trivial)
  intro t ht
  induction ht using Subgroup.closure_induction_right with
  | one => rw [mul_one]
  | mul_right t _ g hg ih => rw [← mul_assoc]; exact ih.trans (h.edge _ hg).reachable
  | mul_inv_cancel t _ g hg ih =>
    rw [← mul_assoc]
    exact ih.trans (h.edge _ (h.symm _ hg)).reachable

theorem word_length (x : G) (w : List G) (hw : ∀ t ∈ w, t ∈ S ∨ t⁻¹ ∈ S) :
    (cayley S).dist x (x*w.prod) ≤ w.length := by
  induction w generalizing x with
  | nil => simp
  | cons t w ih =>
    rw [List.forall_mem_cons] at hw
    have ht : t ∈ S := hw.1.elim id (fun ht => inv_inv t ▸ h.symm _ ht)
    rw [List.prod_cons,←mul_assoc,List.length_cons]
    apply ((h.edge x ht).reachable.dist_triangle_left _).trans
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (h.edge x ht),add_comm]
    exact Nat.succ_le_succ (ih _ hw.2)

theorem walk_word {x y : G} (p : (cayley S).Walk x y) :
    x⁻¹*y ∈ ball S (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons x y z ha p ih =>
    have hz := mem_ball_mul zero_le_one (Nat.cast_nonneg p.length)
      (subset_ball (S:=S) le_rfl ((h.adj _ _).mp ha)) ih
    rw [mul_assoc,mul_inv_cancel_left,add_comm,←Nat.cast_succ] at hz
    exact hz

theorem distance_iff (x y : G) {R : ℝ} (hR : 0 ≤ R) :
    ((cayley S).dist x y : ℝ) ≤ R ↔ x⁻¹*y ∈ ball S R := by
  constructor
  · intro hd
    obtain ⟨p,hp⟩ := h.connected.exists_walk_length_eq_dist x y
    exact ball_mono (by rwa [hp] : (p.length:ℝ) ≤ R) (h.walk_word p)
  · intro hy
    obtain ⟨w,hw,hl,he⟩ := (mem_ball_iff hR).mp hy
    have hu := h.word_length x w hw
    rw [he,mul_inv_cancel_left] at hu
    exact (Nat.cast_le.mpr hu).trans hl

end Marking

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Metric
open scoped Pointwise
open Real Vtlean.NonVN
namespace Vtlean.FiniteSimple
universe u
variable {G : Type u} [Group G]

variable {S : Finset G} {R : ℝ}

/-- Symmetrizing and removing the identity leaves the graph unchanged. -/
theorem cayley_symmMark (S : Finset G) :
    SimpleGraph.mulCayley (symmMark S : Set G) = SimpleGraph.mulCayley (S : Set G) := by
  classical
  rw [symmMark, Finset.coe_erase, SimpleGraph.mulCayley_erase_one, Finset.coe_union,
    Finset.coe_inv, SimpleGraph.mulCayley_union, SimpleGraph.mulCayley_inv, sup_idem]

variable [Nontrivial G]

theorem marking (hs : Subgroup.closure (S : Set G) = ⊤) : Marking (symmMark S) := by
  have h := symmMark_gen hs
  refine ⟨h, symmMark_inv S, by simp, ?_⟩
  by_contra he
  rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.coe_empty, Subgroup.closure_empty] at h
  exact bot_ne_top h

theorem connected (hs : Subgroup.closure (S : Set G) = ⊤) :
    (SimpleGraph.mulCayley (S : Set G)).Connected := by
  rw [← cayley_symmMark S]
  exact (marking hs).connected

theorem dist_iff (hs : Subgroup.closure (S : Set G) = ⊤) (x y : G) (hr : 0 ≤ R) :
    ((SimpleGraph.mulCayley (S : Set G)).dist x y : ℝ) ≤ R ↔ x⁻¹ * y ∈ ball S R := by
  rw [← cayley_symmMark S, ← symmMark_ball S R]
  exact (marking hs).distance_iff x y hr

variable [Finite G]

/-- The diameter is the first radius at which the word ball covers G. -/
theorem diam_le_iff (hs : Subgroup.closure (S : Set G) = ⊤) (hr : 0 ≤ R) :
    ((SimpleGraph.mulCayley (S : Set G)).diam : ℝ) ≤ R ↔ ∀ x, x ∈ ball S R := by
  constructor
  · intro hd x
    have hfin := SimpleGraph.connected_iff_ediam_ne_top.mp (connected hs)
    have h := (dist_iff hs 1 x hr).mp ((Nat.cast_le.mpr (SimpleGraph.dist_le_diam hfin)).trans hd)
    simpa using h
  · intro hf
    obtain ⟨x,y,h⟩ := SimpleGraph.exists_dist_eq_diam (G := SimpleGraph.mulCayley (S : Set G))
    rw [← h]
    exact (dist_iff hs x y hr).mpr (hf _)

theorem diam_pos (hs : Subgroup.closure (S : Set G) = ⊤) :
    1 ≤ (SimpleGraph.mulCayley (S : Set G)).diam :=
  Nat.pos_of_ne_zero (SimpleGraph.connected_iff_diam_ne_zero.mp (connected hs))

theorem diam_lt_order (hs : Subgroup.closure (S : Set G) = ⊤) :
    (SimpleGraph.mulCayley (S : Set G)).diam < Nat.card G := by
  let := Fintype.ofFinite G
  obtain ⟨x,y,h⟩ := SimpleGraph.exists_dist_eq_diam (G := SimpleGraph.mulCayley (S : Set G))
  obtain ⟨p,hp,hl⟩ := (connected hs).exists_path_of_dist x y
  rw [← h, ← hl, Nat.card_eq_fintype_card]
  exact hp.length_lt

end Vtlean.FiniteSimple
end
