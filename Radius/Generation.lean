import Reduction.Balls
import Mathlib.GroupTheory.Subgroup.Simple

noncomputable section -- Vtlean / WordBall
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {S T : Finset G} {R r : ℝ} {x y : G}

/-- If a generator and its inverse never enlarge a ball at one step, every
word stays in that ball. This avoids choosing shortest words. -/
private theorem full_of_stable (hS : Subgroup.closure (S : Set G) = ⊤) (n : ℕ)
    (h : ball S (n + 1 : ℕ) ⊆ ball S n) : ∀ z, z ∈ ball S n := by
  classical
  have step (a b : G) (ha : a ∈ ball S n) (hb : b ∈ alphabet S) :
      a * b ∈ ball S n := by
    apply h
    simp only [ball, Nat.floor_natCast] at ha ⊢
    rw [pow_succ]
    exact Finset.mul_mem_mul ha hb
  intro z
  have hz : z ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  exact Subgroup.closure_induction_right (p := fun a _ => a ∈ ball S n)
    (one_ball S _)
    (fun x _ y hy hx => step x y hx (letters hy))
    (fun x _ y hy hx => step x _ hx (inv_alphabet.mpr (letters hy))) hz

theorem trivial_growth (hS : Subgroup.closure (S : Set G) = ⊤)
    (hne : ¬ ∀ x, x ∈ ball S R) (hR : 0 ≤ R) :
    ⌊R⌋₊ + 1 ≤ (ball S R).card := by
  classical
  suffices aux : ∀ n : ℕ, (n : ℝ) ≤ R → n + 1 ≤ (ball S n).card by
    exact (aux ⌊R⌋₊ (Nat.floor_le hR)).trans (Finset.card_le_card (ball_mono (Nat.floor_le hR)))
  intro n
  induction n with
  | zero =>
    intro _
    exact Finset.card_pos.mpr ⟨1, one_ball _ _⟩
  | succ n ih =>
    intro hn
    have hr : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hstrict : ball S n ⊂ ball S (n + 1 : ℕ) :=
      ⟨ball_mono hr, fun h => hne fun z =>
        ball_mono (hr.trans hn) (full_of_stable hS n h z)⟩
    exact Nat.succ_le_of_lt ((ih (hr.trans hn)).trans_lt (Finset.card_lt_card hstrict))

theorem radius_lt_card (hS : Subgroup.closure (S : Set G) = ⊤)
    (hne : ¬ ∀ x, x ∈ ball S R) (hR : 0 ≤ R) :
    R < (ball S R).card := by
  have h : ((⌊R⌋₊ + 1 : ℕ) : ℝ) ≤ (ball S R).card := by
    exact_mod_cast trivial_growth hS hne hR
  push_cast at h
  exact (Nat.lt_floor_add_one R).trans_le h

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Metric
open scoped Pointwise
open Real Vtlean.NonVN
namespace Vtlean.FiniteSimple
universe u
variable {G : Type u} [Group G]

variable {S : Finset G} {R : ℝ}

variable [Nontrivial G] [Finite G]

theorem card_at_diam (hs : Subgroup.closure (S : Set G) = ⊤) :
    (ball S (SimpleGraph.mulCayley (S : Set G)).diam).card = Nat.card G := by
  have hf := (diam_le_iff hs (Nat.cast_nonneg _)).mp le_rfl
  have hu : (ball S (SimpleGraph.mulCayley (S : Set G)).diam : Set G) = Set.univ :=
    Set.eq_univ_of_forall hf
  rw [← Set.ncard_coe_finset, hu, Set.ncard_univ]

end Vtlean.FiniteSimple
end

noncomputable section -- Vtlean / Products
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {A K : Subgroup G} {S : Finset G} {r L : ℝ}
open scoped Finset

/-- If translates are distinct modulo A, powers followed by a word in A
are uniquely decodable. The order of multiplication matters. -/
theorem product_inj (A : Subgroup G) (t : G) (n : ℕ) (T : Finset G)
    (hT : ∀ x ∈ T, x ∈ A)
    (hf : ∀ i < n, ∀ j < n, (t ^ i)⁻¹ * t ^ j ∈ A → i = j) :
    Set.InjOn (fun p : ℕ × G => t ^ p.1 * p.2) ↑(Finset.range n ×ˢ T) := by
  rintro ⟨i,x⟩ hi ⟨j,y⟩ hj he
  have hi' := Finset.mem_product.mp hi
  have hj' := Finset.mem_product.mp hj
  change t ^ i * x = t ^ j * y at he
  have eq : (t ^ i)⁻¹ * t ^ j = x * y⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← he, inv_mul_cancel_left]
  have e : i = j := hf i (Finset.mem_range.mp hi'.1) j (Finset.mem_range.mp hj'.1)
    (eq.symm ▸ A.mul_mem (hT _ hi'.2) (A.inv_mem (hT _ hj'.2)))
  subst j
  exact Prod.ext rfl (mul_left_cancel he)

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Shrink
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {S T : Finset G} {R V : ℝ}

theorem binary_cosets {J : Subgroup G} {t : G} (ht : t ∉ J) :
    ∀ i < 2, ∀ j < 2, (t ^ (i : ℕ))⁻¹ * t ^ (j : ℕ) ∈ J → i = j := by
  intro i hi j hj
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [ht]

/-- Build a binary cube in the ball unless a smaller submarking already
generates the whole group. This does not choose a minimal presentation. -/
theorem generator_cube (hS : Subgroup.closure (S : Set G) = ⊤)
    (m : ℕ) (h : ∀ T : Finset G, T ⊆ S → T.card < m → Subgroup.closure (T : Set G) ≠ ⊤) :
    ∃ T A : Finset G, T ⊆ S ∧ T.card ≤ m ∧ A.card = 2 ^ m ∧
      (∀ x ∈ A, x ∈ Subgroup.closure (T : Set G)) ∧ A ⊆ ball S m := by
  classical
  induction m with
  | zero => exact ⟨∅,{1},by simp⟩
  | succ m ih =>
    obtain ⟨T,A,hT,hn,ha,hj,hb⟩ := ih (fun T ht hcard => h T ht (by omega))
    let J := Subgroup.closure (T : Set G)
    have ex : ∃ t ∈ S, t ∉ J := by
      by_contra! he
      have le : Subgroup.closure (S : Set G) ≤ J := (Subgroup.closure_le J).mpr (fun _ hx => he _ hx)
      rw [hS] at le
      exact (h T hT (by omega)) (top_unique le)
    obtain ⟨t,ht,hout⟩ := ex
    let K := Subgroup.closure (↑(insert t T : Finset G) : Set G)
    have hK : J ≤ K := Subgroup.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert t T))
    have htK : t ∈ K := Subgroup.subset_closure (Finset.mem_insert_self _ _)
    refine ⟨insert t T,(Finset.range 2 ×ˢ A).image (fun p : ℕ × G => t ^ p.1 * p.2),
      Finset.insert_subset ht hT,(Finset.card_insert_le t T).trans (Nat.succ_le_succ hn),?_,?_,?_⟩
    · rw [Finset.card_image_iff.mpr (product_inj J t 2 A hj (binary_cosets hout)),
        Finset.card_product, Finset.card_range, ha, pow_succ']
    · intro z hz
      obtain ⟨⟨i,x⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      exact K.mul_mem (K.pow_mem htK i) (hK (hj x (Finset.mem_product.mp hp).2))
    · intro z hz
      obtain ⟨⟨i,x⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      have hi : i < 2 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hm : t ^ i ∈ ball S 1 := by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp
        · simpa using (show t ∈ ball S 1 from subset_ball le_rfl ht)
      rw [Nat.cast_succ, add_comm]
      exact mem_ball_mul zero_le_one (Nat.cast_nonneg _) hm (hb (Finset.mem_product.mp hp).2)

theorem shrink_generators (hS : Subgroup.closure (S : Set G) = ⊤)
    (hV : 0 ≤ V) (hr : 2*V + 1 ≤ R) (hv : log ((ball S R).card : ℝ) ≤ V) :
    ∃ T : Finset G, Subgroup.closure (T : Set G) = ⊤ ∧
      (∀ x ∈ T, x⁻¹ ∈ T) ∧ 1 ∉ T ∧ (T.card : ℝ) ≤ 4*V ∧
      ∀ r : ℝ, ball T r ⊆ ball S r := by
  let m := ⌊2 * V⌋₊ + 1
  have hm : (m : ℝ) ≤ R := by
    unfold m
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2*V by positivity)]
  have ex : ∃ U : Finset G, U ⊆ S ∧ U.card < m ∧ Subgroup.closure (U : Set G) = ⊤ := by
    by_contra! he
    obtain ⟨T,A,_,_,ha,_,hb⟩ := generator_cube hS m he
    have le := Finset.card_le_card (hb.trans (ball_mono hm))
    rw [ha] at le
    have hcast : (2:ℝ)^m ≤ ((ball S R).card : ℝ) := by exact_mod_cast le
    have hlog := (Real.log_le_log (by positivity) hcast).trans hv
    rw [Real.log_pow] at hlog
    have hlt : 2*V < (m : ℝ) := by
      unfold m
      push_cast
      exact Nat.lt_floor_add_one _
    nlinarith [half_le_log_two, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨U,hu,hcard,hgen⟩ := ex
  refine ⟨symmMark U,symmMark_gen hgen,symmMark_inv _,by simp,?_,?_⟩
  · have hu' : (U.card : ℝ) ≤ 2*V :=
      (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_lt_succ hcard)
    have hc : ((symmMark U).card : ℝ) ≤ 2*(U.card : ℝ) := by exact_mod_cast symmMark_card U
    linarith
  · intro r
    rw [symmMark_ball]
    exact ball_mono_set hu

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Milnor
/-!
# Generalized Milnor lemma

The finite normal generators have length at most w + 2(m−1).
We keep the exact quadratic cost m(m+w+1) in the original metric.
-/

open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open Subgroup
variable {S T : Finset G} {m : ℕ} {w R : ℝ}

/-- Conventions agree with the right action t^g = g⁻¹ t g in the draft. -/
def conjugates (S T : Finset G) (i : ℕ) : Finset G := by
  classical
  exact (T ×ˢ ball S i).image (fun p => p.2⁻¹ * p.1 * p.2)

@[simp] theorem mem_conjugates {z : G} {i : ℕ} :
    z ∈ conjugates S T i ↔ ∃ t ∈ T, ∃ g ∈ ball S i, g⁻¹*t*g = z := by
  classical
  simp only [conjugates, Finset.mem_image, Prod.exists, Finset.mem_product]
  constructor
  · rintro ⟨t,g,⟨ht,hg⟩,rfl⟩
    exact ⟨t,ht,g,hg,rfl⟩
  · rintro ⟨t,ht,g,hg,rfl⟩
    exact ⟨t,g,⟨ht,hg⟩,rfl⟩

theorem conjugates_mono {i j : ℕ} (h : i ≤ j) : conjugates S T i ⊆ conjugates S T j := by
  intro z hz
  obtain ⟨t,ht,g,hg,rfl⟩ := mem_conjugates.mp hz
  exact mem_conjugates.mpr ⟨t,ht,g,ball_mono (Nat.cast_le.mpr h) hg,rfl⟩

theorem subset_conjugates (S T : Finset G) (i : ℕ) : T ⊆ conjugates S T i := by
  intro t ht
  exact mem_conjugates.mpr ⟨t,ht,1,one_ball _ _,by simp⟩

theorem conjugates_symm (hs : ∀ t ∈ T, t⁻¹ ∈ T) (S : Finset G) (i : ℕ) :
    ∀ t ∈ conjugates S T i, t⁻¹ ∈ conjugates S T i := by
  intro x hx
  obtain ⟨t,ht,g,hg,rfl⟩ := mem_conjugates.mp hx
  exact mem_conjugates.mpr ⟨_,hs t ht,g,hg,by simp [mul_assoc]⟩

theorem conjugates_length (hw : 0 ≤ w) (hT : T ⊆ ball S w) (i : ℕ) :
    conjugates S T i ⊆ ball S (w+2*i) := by
  intro z hz
  obtain ⟨t,ht,g,hg,rfl⟩ := mem_conjugates.mp hz
  rw [show w+2*i = (i:ℝ)+w+i by ring]
  exact mem_ball_mul (by positivity) (by positivity)
    (mem_ball_mul (Nat.cast_nonneg i) hw (mem_ball_inv hg) (hT ht)) hg

def conjGroup (S T : Finset G) (i : ℕ) := closure (conjugates S T i : Set G)

theorem conjGroup_mono {i j : ℕ} (h : i ≤ j) : conjGroup S T i ≤ conjGroup S T j :=
  closure_mono (Finset.coe_subset.mpr (conjugates_mono h))

theorem conjGroup_le (S T : Finset G) (i : ℕ) :
    conjGroup S T i ≤ normalClosure (T : Set G) := by
  apply (closure_le _).mpr
  intro x hx
  obtain ⟨t,ht,g,hg,rfl⟩ := mem_conjugates.mp hx
  exact Normal.conj_mem' inferInstance t (subset_normalClosure ht) g

theorem conjugate_next {i : ℕ} {s : G} (hs : s ∈ ball S 1) {t : G} (ht : t ∈ conjGroup S T i) :
    s⁻¹ * t * s ∈ conjGroup S T (i+1) := by
  change t ∈ closure (conjugates S T i : Set G) at ht
  induction ht using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨z,hz,g,hg,rfl⟩ := mem_conjugates.mp hy
    apply Subgroup.subset_closure
    apply mem_conjugates.mpr
    exact ⟨z,hz,g*s,by rw [Nat.cast_succ]; exact mem_ball_mul (by positivity) zero_le_one hg hs,
      by simp [mul_assoc]⟩
  | one => simp
  | mul x y _ _ hx hy =>
    simpa only [mul_assoc,mul_inv_cancel_left] using (conjGroup S T (i+1)).mul_mem hx hy
  | inv x _ hx => simpa [mul_assoc] using (conjGroup S T (i+1)).inv_mem hx

theorem conjGroup_stabilizes (hS : closure (S : Set G) = ⊤) {i : ℕ}
    (h : conjGroup S T (i+1) ≤ conjGroup S T i) :
    conjGroup S T i = normalClosure (T : Set G) := by
  have hn : (conjGroup S T i).Normal := by
    rw [← normalizer_eq_top_iff]
    apply top_unique
    rw [← hS, closure_le]
    intro s hs
    have h1 : s ∈ ball S 1 := subset_ball le_rfl hs
    apply mem_normalizer_iff''.mpr
    intro y
    constructor
    · exact fun hy => h (conjugate_next h1 hy)
    · intro hy
      have ha := h (conjugate_next (mem_ball_inv h1) hy)
      simpa only [inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using ha
  exact le_antisymm (conjGroup_le _ _ _)
    (normalClosure_le_normal (fun _ ht => subset_closure (subset_conjugates S T i ht)))

/-- Successive strict increases provide a cube at the quadratic radius.
At stage i+1 only the new letter costs w+2(i+1). -/
theorem conjugate_cube (hS : closure (S : Set G) = ⊤)
    (hw : 0 ≤ w) (hT : T ⊆ ball S w) (m : ℕ)
    (hneq : ∀ i < m, conjGroup S T i ≠ normalClosure (T : Set G)) :
    ∃ A : Finset G, A.card = 2^m ∧ (∀ x ∈ A, x ∈ conjGroup S T m) ∧
      A ⊆ ball S (m*(m+w+1)) := by
  classical
  induction m with
  | zero => exact ⟨{1},by simp⟩
  | succ m ih =>
    obtain ⟨B,hB,hJ,hb⟩ := ih (fun i hi => hneq i (by omega))
    have ex : ∃ t ∈ conjugates S T (m+1), t ∉ conjGroup S T m := by
      by_contra! he
      exact hneq m (Nat.lt_succ_self m)
        (conjGroup_stabilizes hS ((closure_le _).mpr (fun _ hx => he _ hx)))
    obtain ⟨t,ht,hout⟩ := ex
    let K := conjGroup S T (m+1)
    have htK : t ∈ K := Subgroup.subset_closure ht
    refine ⟨(Finset.range 2 ×ˢ B).image (fun p : ℕ × G => t ^ p.1 * p.2),?_,?_,?_⟩
    · rw [Finset.card_image_iff.mpr (product_inj _ t 2 B hJ (binary_cosets hout)),
        Finset.card_product, Finset.card_range, hB, pow_succ']
    · intro z hz
      obtain ⟨⟨i,x⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      exact K.mul_mem (K.pow_mem htK i)
        (conjGroup_mono (Nat.le_succ m) (hJ x (Finset.mem_product.mp hp).2))
    · intro z hz
      obtain ⟨⟨i,x⟩,hp,rfl⟩ := Finset.mem_image.mp hz
      have hi : i < 2 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hm : t ^ i ∈ ball S (w + 2*↑(m+1)) := by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simp
        · simpa only [pow_one] using conjugates_length hw hT (m+1) ht
      rw [show (↑(m+1):ℝ)*(↑(m+1)+w+1) = (w + 2*↑(m+1))+m*(m+w+1) by push_cast; ring]
      exact mem_ball_mul (by positivity) (by positivity) hm (hb (Finset.mem_product.mp hp).2)

/-- Eberhard–Manners, generalized Milnor lemma, with no finiteness,
residual finiteness, or decidable equality assumption on G. -/
theorem milnor (hS : closure (S : Set G) = ⊤)
    (hw : 0 ≤ w) (hT : T ⊆ ball S w)
    (hcost : (m:ℝ)*(m+w+1) ≤ R) (hvol : (ball S R).card < 2^m) :
    closure (conjugates S T (m-1) : Set G) = normalClosure (T : Set G) := by
  by_cases he : ∃ i < m, conjGroup S T i = normalClosure (T : Set G)
  · obtain ⟨i,hi,h⟩ := he
    exact le_antisymm (conjGroup_le _ _ _) (h.ge.trans (conjGroup_mono (by omega)))
  push Not at he
  obtain ⟨A,hA,_,hb⟩ := conjugate_cube hS hw hT m he
  exact (hvol.not_ge (hA ▸ Finset.card_le_card (hb.trans (ball_mono hcost)))).elim

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Refine
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- Derived terms as ambient subgroups, avoiding successive subtype changes. -/
def derived (N : Subgroup G) : ℕ → Subgroup G
  | 0 => N
  | n+1 => ⁅derived N n, derived N n⁆

end Vtlean.NonVN
end

noncomputable section -- Vtlean / DerivedGenerators
/-!
# Short generators for each derived layer

All conjugators are measured using S throughout the construction.
The error parameter ν is kept uniform over the derived series.
-/

open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

open Subgroup
open scoped commutatorElement
variable {S T : Finset G} {m i : ℕ} {w R W ν : ℝ}

/-- The draft uses a⁻¹b⁻¹ab while Mathlib uses aba⁻¹b⁻¹. -/
def bracket (a b : G) : G := ⁅a⁻¹,b⁻¹⁆

theorem bracket_def (a b : G) : bracket a b = a⁻¹*b⁻¹*a*b := by
  simp [bracket,commutatorElement_def]

def brackets (T : Finset G) : Finset G := by
  classical
  exact (T ×ˢ T).image (fun p => bracket p.1 p.2)

@[simp] theorem mem_brackets {z : G} :
    z ∈ brackets T ↔ ∃ a ∈ T, ∃ b ∈ T, bracket a b = z := by
  classical
  simp only [brackets,Finset.mem_image,Prod.exists,Finset.mem_product]
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,rfl⟩
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,b,⟨ha,hb⟩,rfl⟩

theorem brackets_symm (T : Finset G) : ∀ t ∈ brackets T, t⁻¹ ∈ brackets T := by
  intro t ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_brackets.mp ht
  exact mem_brackets.mpr ⟨b,hb,a,ha,(commutatorElement_inv _ _).symm⟩

theorem brackets_length (hw : 0 ≤ w) (hT : T ⊆ ball S w) :
    brackets T ⊆ ball S (4*w) := by
  intro t ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_brackets.mp ht
  rw [bracket_def, show 4*w = w+w+w+w by ring]
  exact mem_ball_mul (by positivity) hw (mem_ball_mul (by positivity) hw
    (mem_ball_mul hw hw (mem_ball_inv (hT ha)) (mem_ball_inv (hT hb))) (hT ha)) (hT hb)

theorem normal_brackets {N : Subgroup G} [N.Normal] (hT : closure (T : Set G) = N) :
    normalClosure (brackets T : Set G) = ⁅N,N⁆ := by
  apply le_antisymm
  · apply normalClosure_le_normal
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_brackets.mp hz
    exact commutator_mem_commutator (N.inv_mem (hT.le (Subgroup.subset_closure ha)))
      (N.inv_mem (hT.le (Subgroup.subset_closure hb)))
  let K := normalClosure (brackets T : Set G)
  let q := QuotientGroup.mk' K
  have hq : ∀ x y : G, bracket x y ∈ K ↔ Commute (q x) (q y) := by
    intro x y
    rw [← QuotientGroup.eq_one_iff]
    change q ⁅x⁻¹,y⁻¹⁆ = 1 ↔ _
    rw [map_commutatorElement,map_inv,map_inv,commutatorElement_eq_one_iff_commute,
      Commute.inv_inv_iff]
  rw [← hT,commutator_le]
  intro x hx y hy
  rw [← QuotientGroup.eq_one_iff]
  change q ⁅x,y⁆ = 1
  rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
  induction hx, hy using Subgroup.closure_induction₂ with
  | mem a b ha hb => exact (hq a b).mp (subset_normalClosure (mem_brackets.mpr ⟨a,ha,b,hb,rfl⟩))
  | one_left x _ => rw [map_one]; exact Commute.one_left _
  | one_right x _ => rw [map_one]; exact Commute.one_right _
  | mul_left _ _ _ _ _ _ h h' => rw [map_mul]; exact h.mul_left h'
  | mul_right _ _ _ _ _ _ h h' => rw [map_mul]; exact h.mul_right h'
  | inv_left _ _ _ _ h => rw [map_inv]; exact h.inv_left
  | inv_right _ _ _ _ h => rw [map_inv]; exact h.inv_right

/-- One contraction with a constant error. -/
theorem contraction_step (hν : 0 ≤ ν) (hsmall : ν ≤ 1/16) (t : ℝ) :
    2*(t/4+2*ν)^2 + ν ≤ t^2/4+2*ν := by
  nlinarith [sq_nonneg (t-8*ν), mul_nonneg hν (show 0 ≤ 1-16*ν by linarith)]

theorem quadratic_contraction (hν : 0 ≤ ν) (hsmall : ν ≤ 1/16)
    (A : ℕ → ℝ) (hA : ∀ n, 0 ≤ A n) (h : ∀ n, A (n+1) ≤ 2*(A n)^2 + ν) (i : ℕ) :
    A i ≤ (4*A 0)^(2^i : ℕ)/4 + 2*ν := by
  induction i with
  | zero => simp only [pow_zero,pow_one]; linarith
  | succ i ih =>
    rw [pow_succ, pow_mul]
    exact (h i).trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hA i) ih 2) (by norm_num : (0:ℝ) ≤ 2)) ν).trans
      (contraction_step hν hsmall _))

def layer (S T : Finset G) (m : ℕ) : ℕ → Finset G
  | 0 => T
  | i + 1 => conjugates S (brackets (layer S T m i)) (m-1)

def lengthBudget (w : ℝ) (m i : ℕ) : ℝ := 4^i * (w + m) - m

def displacementBudget (ν : ℝ) (i : ℕ) : ℝ :=
  (1/25)^(2^i : ℕ) / 4 + 2*ν

theorem layer_symm (hs : ∀ t ∈ T, t⁻¹ ∈ T) (S : Finset G) (m i : ℕ) :
    ∀ t ∈ layer S T m i, t⁻¹ ∈ layer S T m i := by
  cases i with
  | zero => exact hs
  | succ i => exact conjugates_symm (brackets_symm _) _ _

theorem layer_succ {t : G} (ht : t ∈ layer S T m (i+1)) :
    ∃ a ∈ layer S T m i, ∃ b ∈ layer S T m i, ∃ g ∈ ball S (m:ℝ),
      g⁻¹*bracket a b*g = t := by
  obtain ⟨z,hz,g,hg,rfl⟩ := mem_conjugates.mp ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_brackets.mp hz
  exact ⟨a,ha,b,hb,g,ball_mono (Nat.cast_le.mpr (Nat.sub_le _ _)) hg,rfl⟩

theorem length_nonneg (hw : 0 ≤ w) (m i : ℕ) : 0 ≤ lengthBudget w m i := by
  unfold lengthBudget
  have h : 1 ≤ (4:ℝ)^i := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ w + m by positivity)]

theorem layer_length (hw : 0 ≤ w) (hT : T ⊆ ball S w) (m i : ℕ) :
    layer S T m i ⊆ ball S (lengthBudget w m i) := by
  induction i with
  | zero => simpa [layer,lengthBudget] using hT
  | succ i ih =>
    rw [layer]
    refine (conjugates_length (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (length_nonneg hw m i))
      (brackets_length (length_nonneg hw _ _) ih) (m-1)).trans (ball_mono ?_)
    unfold lengthBudget
    rw [pow_succ]
    linarith [show ((m-1 : ℕ) : ℝ) ≤ m by exact_mod_cast Nat.sub_le m 1]

theorem layer_short {n : ℕ} (hw : 0 ≤ w) (hT : T ⊆ ball S w)
    (hW : 4^n * (w + m) ≤ W) (hi : i ≤ n) :
    layer S T m i ⊆ ball S W := by
  refine (layer_length hw hT m i).trans (ball_mono (le_trans ?_ hW))
  unfold lengthBudget
  exact (sub_le_self _ (Nat.cast_nonneg m)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hi) (by positivity))

theorem derived_normal (N : Subgroup G) [N.Normal] (n : ℕ) : (derived N n).Normal := by
  induction n with
  | zero => exact (inferInstance : N.Normal)
  | succ n ih =>
    rw [derived]
    exact commutator_normal _ _

theorem layer_generates {N : Subgroup G} [N.Normal] {n : ℕ}
    (hS : closure (S : Set G) = ⊤) (hw : 0 ≤ w) (hT : T ⊆ ball S w)
    (hgen : closure (T : Set G) = N)
    (hW : 4^n * (w + m) ≤ W) (hcost : (m:ℝ)*(m+4*W+1) ≤ R)
    (hvol : (ball S R).card < 2^m) (hi : i ≤ n) :
    closure (layer S T m i : Set G) = derived N i := by
  induction i with
  | zero => exact hgen
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    have hW' : 0 ≤ W := (show 0 ≤ 4^n * (w + m) by positivity).trans hW
    have hn := derived_normal N i
    rw [layer,derived,milnor hS (by positivity : 0 ≤ 4*W)
      (brackets_length hW' (layer_short hw hT hW hi')) hcost hvol]
    exact normal_brackets (ih hi')

/-- The required commutator estimate is uniform for a and b in the
original W-ball and a conjugator in the original m-ball. -/
def CommBound (S : Finset G) (W : ℝ) (m : ℕ) (ν : ℝ) (d : G → ℝ) : Prop :=
  ∀ a ∈ ball S W, ∀ b ∈ ball S W, ∀ g ∈ ball S (m:ℝ), ∀ A : ℝ, 0 ≤ A →
    d a ≤ A → d b ≤ A → d (g⁻¹*bracket a b*g) ≤ 2*A^2+ν

theorem layer_displacement {n : ℕ} {d : G → ℝ}
    (hw : 0 ≤ w) (hT : T ⊆ ball S w) (hW : 4^n * (w + m) ≤ W)
    (hν : 0 ≤ ν) (hsmall : ν ≤ 1/16) (hcomm : CommBound S W m ν d)
    (hd : ∀ t ∈ T, d t ≤ 1/100) (hi : i ≤ n) :
    ∀ t ∈ layer S T m i, d t ≤ displacementBudget ν i := by
  induction i with
  | zero =>
    intro t ht
    change t ∈ T at ht
    simp only [displacementBudget,pow_zero,pow_one]
    linarith [hd t ht]
  | succ i ih =>
    intro t ht
    obtain ⟨a,ha,b,hb,g,hg,rfl⟩ := layer_succ ht
    have hi' := Nat.le_of_succ_le hi
    have hshort := layer_short hw hT hW hi'
    have hh : 0 ≤ displacementBudget ν i := by unfold displacementBudget; positivity
    apply (hcomm a (hshort ha) b (hshort hb) g hg _ hh (ih hi' _ ha) (ih hi' _ hb)).trans
    unfold displacementBudget
    rw [pow_succ (2:ℕ) i,pow_mul]
    exact contraction_step hν hsmall _

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Reduction
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

def depth (x : ℝ) : ℕ := ⌈log x / log 2⌉₊ + 4

end Vtlean.NonVN
end

noncomputable section -- Vtlean / Window
open scoped Pointwise
open Real
namespace Vtlean.NonVN
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

variable {C V x W : ℝ} {k : ℕ}

theorem two_depth (hx : 1 ≤ x) :
    x ≤ (2:ℝ)^⌈log x/log 2⌉₊ ∧ (2:ℝ)^⌈log x/log 2⌉₊ ≤ 2*x := by
  have hx' : 0 < x := by linarith
  have hl : 0 < log 2 := by linarith [half_le_log_two]
  have hh := Nat.ceil_lt_add_one (div_nonneg (log_nonneg hx) hl.le)
  constructor
  · apply (Real.log_le_log_iff hx' (by positivity)).mp
    rw [log_pow]
    exact (div_le_iff₀ hl).mp (Nat.le_ceil _)
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_mul (by norm_num) hx'.ne']
    have ht := mul_lt_mul_of_pos_right hh hl
    rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at ht
    linarith

theorem depth_cost (hx : 1 ≤ x) : (4:ℝ)^depth x ≤ 1024*x^2 := by
  have h := (two_depth hx).2
  unfold depth
  rw [pow_add,show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul,mul_comm 2, pow_mul]
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

theorem depth_decay (hx : 1 ≤ x) :
    ((1:ℝ)/25)^(2^(depth x - 1) : ℕ) ≤ exp (-2*x) := by
  have h := (two_depth hx).1
  have he : 2*x ≤ (↑(2^(depth x-1) : ℕ) : ℝ) := by
    unfold depth
    rw [show ⌈log x/log 2⌉₊+4-1=⌈log x/log 2⌉₊+3 by omega]
    push_cast
    rw [pow_add]
    linarith
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  have h25 : log ((1:ℝ)/25) ≤ -1 := by
    rw [one_div,log_inv]
    have h4 : 1 ≤ log ((2:ℝ)^2) := by
      rw [log_pow]
      push_cast
      linarith [half_le_log_two]
    linarith [h4.trans (log_le_log (by norm_num) (show (2:ℝ)^2 ≤ 25 by norm_num))]
  nlinarith [mul_le_mul_of_nonneg_left h25 (Nat.cast_nonneg (α:=ℝ) (2^(depth x-1)))]

end Vtlean.NonVN
end
