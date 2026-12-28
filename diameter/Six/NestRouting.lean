import Six.NestTree
import Six.NestChain
import Six.NestLoss

/-!
# Nested walks give a large word ball

Lines 879–902 and 981–1033. The probabilities on two walks are pushed
forward to permutations before the leaf union bound. Each row hypothesis
concerns the actual permutations given by signed alternating blocks.
-/

noncomputable section
open Finset Equiv
open Six.NestTree Six.NestChain Six.NestLoss

namespace Six.NestRouting

variable {α W : Type*} [Fintype W] {B : ℕ → Set (Perm α)}
variable {A C : Perm α} {r L k q : ℕ}

lemma eval_cost (ball : Budget B) (one : 1 ∈ B 0) (ha : A ∈ B r) (hc : C ∈ B r)
    (w : List Letter) : eval A C w ∈ B (w.length * r) := by
  induction w with
  | nil => simpa [eval] using one
  | cons a t ih =>
    have h : act A C a ∈ B r := by
      rcases a with ⟨c,s⟩
      cases c <;> cases s
      · exact ha
      · exact ball.inv ha
      · exact hc
      · exact ball.inv hc
    rw [eval, List.length_cons, Nat.succ_mul]
    exact ball.mul ih h


variable [Fintype α] [DecidableEq α]

def push (u : W → W → Perm α) (p : W → W → ℝ) (g : Perm α) :=
  ∑ a, ∑ b, if u a b = g then p a b else 0

lemma push_total (u : W → W → Perm α) (p : W → W → ℝ) :
    ∑ g, push u p g = ∑ a, ∑ b, p a b := by
  unfold push
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp

lemma push_support {u : W → W → Perm α} {p : W → W → ℝ} {g : Perm α}
    (h : 0 < push u p g) : ∃ a b, u a b = g ∧ p a b ≠ 0 := by
  by_contra! bad
  apply h.ne'
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  split
  · exact bad _ _ ‹_›
  · rfl

lemma push_event (u : W → W → Perm α) (p : W → W → ℝ) (y : α) (J : Finset α) :
    (∑ g, if g y ∈ J then push u p g else 0) =
      ∑ a, ∑ b, if u a b y ∈ J then p a b else 0 := by
  trans ∑ g : Perm α, ∑ a, ∑ b,
    if u a b = g then (if g y ∈ J then p a b else 0) else 0
  · apply sum_congr rfl
    intro g _
    by_cases hg : g y ∈ J <;> simp [push, hg]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp



local notation "deg" => (Fintype.card α : ℝ)

/-- Move the common-image law from pairs of indices to actual permutations. -/
theorem leaf_of_flat {p : W → ℝ} {w : W → Perm α} {U : Finset α} {F : Set α}
    {η : ℝ} (ball : Budget B) (hn : 2 ≤ deg)
    (hη : 0 ≤ η) (he : η ≤ 1 / 18200) (hq : (q:ℝ) ≤ η * deg)
    (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (hu : ∀ x ∈ U, ∃ y ∈ U, x ≠ y)
    (hcost : ∀ a, w a ∈ B r) (hfix : ∀ a, ∀ y ∈ F, w a y = y)
    (flat : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → FlatPair deg η p w x y) :
    LeafLaw B U F q (r+r) (204*η) := by
  intro x hx z hz
  obtain ⟨μ,hnn,ht,hgood,hbound⟩ :=
    route_law (U := (U : Set α)) hn rfl hη he hp h1 hu hfix flat hx hz
  let u := fun a b => (w a)⁻¹ * w b
  refine ⟨push u μ, ?_, (push_total u μ).trans ht, ?_, ?_⟩
  · intro g
    apply sum_nonneg
    intro a _
    apply sum_nonneg
    intro b _
    split
    · exact hnn a b
    · exact le_rfl
  · intro g hg
    obtain ⟨a,b,rfl,hp'⟩ := push_support hg
    have good := hgood a b hp'
    exact ⟨ball.mul (ball.inv (hcost a)) (hcost b), good.2, good.1⟩
  · intro y hy hyx J hj
    rw [push_event]
    apply (hbound y hy hyx.symm J).trans
    have hj' : (J.card:ℝ) ≤ η * deg := (Nat.cast_le.mpr hj).trans hq
    have aux : 4 * (J.card:ℝ) / deg ≤ 4 * η :=
      (div_le_iff₀ (by linarith : 0 < deg)).mpr (by linarith)
    linarith only [aux]


/-- One walk, starting with the conjugate block of colour C. -/
def single (A C : Perm α) (s : W → List Bool) (i : ℕ) (a : W) :=
  eval A C (Six.NestChain.walk i true (s a))

omit [Fintype W] [Fintype α] [DecidableEq α] in
lemma single_cost (ball : Budget B) (one : 1 ∈ B 0) (ha : A ∈ B r) (hc : C ∈ B r)
    {s : W → List Bool} (hs : ∀ a, (s a).length ≤ L) (i : ℕ) (a : W) :
    single A C s i a ∈ B (2^i * (2*L*r)) := by
  apply ball.mono _ (eval_cost ball one ha hc _)
  calc
    _ ≤ 2 * (s a).length * 2^i * r :=
      Nat.mul_le_mul_right _ (walk_length_le _ _ _)
    _ ≤ 2 * L * 2^i * r := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hs a)))
    _ = _ := by ring

omit [Fintype W] [Fintype α] [DecidableEq α] in
lemma product_cost (ball : Budget B) (one : 1 ∈ B 0)
    {w : W → Perm α} (hw : ∀ a, w a ∈ B r) (m : ℕ) (a : Fin m → W) :
    wordPerm w m a ∈ B (m * r) := by
  induction m with
  | zero => simpa [wordPerm] using one
  | succ m ih =>
    rw [wordPerm, Nat.succ_mul, Nat.add_comm]
    exact ball.mul (hw _) (ih _)

omit [Fintype W] in
lemma two_letters (U : Finset α) (hn : 2 ≤ deg) {η : ℝ}
    (he : η ≤ 1 / 18200) (hq : (q:ℝ) ≤ η * deg) (hu : Uᶜ.card ≤ q)
    (x : α) (_hx : x ∈ U) : ∃ y ∈ U, x ≠ y := by
  by_contra! bad
  have hsmall : U.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb =>
    (bad a ha).symm.trans (bad b hb))
  have hle : Fintype.card α ≤ 1 + q := by
    have := card_add_card_compl U
    omega
  have hle' : deg ≤ 1 + q := by exact_mod_cast hle
  linarith only [hle',hq,hn,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (Fintype.card α))]


theorem volume_tree {d e T : ℕ}
    {s : W → List Bool} {p : W → ℝ} {U : ℕ → Finset α} {η : ℝ}
    (ball : Budget B) (one : 1 ∈ B 0) (ha : A ∈ B r) (hc : C ∈ B r)
    (hn : 2 ≤ deg) (tree : Tree d e k) (price : k * 2^d * (60 * L * r) ≤ T) (hη : 0 ≤ η) (he : η ≤ 1 / 18200)
    (hq : (q:ℝ) ≤ η * deg) (hsmall : k * (204 * η) < 1)
    (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) (hs : ∀ a, (s a).length ≤ L)
    (size : ∀ j ≤ e, (U j)ᶜ.card ≤ q)
    (fresh : ∀ j < e, ∃ Z : Finset α, k ≤ Z.card ∧ ∀ x ∈ Z,
      x ∈ U j ∧ A x = x ∧ A (stage A C j x) = stage A C j x ∧ stage A C j x ≠ x)
    (flat : ∀ j ≤ e, ∀ x ∈ U j, ∀ y ∈ U j, x ≠ y →
      FlatPair deg η (wordMass p 15) (wordPerm (single A C s j) 15) x y) :
    (U 0).card.descFactorial k ≤ Nat.card ↥(B T) := by

  have loops : ∀ j < e, ∃ Z : Finset α, k ≤ Z.card ∧
      ∀ x ∈ Z, x ∈ U j ∧ x ∈ pins A C (j+1) := by
    intro j hj
    obtain ⟨Z,hz,hz'⟩ := fresh j hj
    refine ⟨Z,hz,fun x hx => ⟨(hz' x hx).1, ?_⟩⟩
    exact ((mem_fresh_iff A C j x).mpr (hz' x hx).2).1
  have laws : ∀ j ≤ e, LeafLaw B (U j) (pins A C j) q
      (2^j * (60 * L * r)) (204 * η) := by
    intro j hj
    have fixes : ∀ a, ∀ x ∈ pins A C j, single A C s j a x = x :=
      fun a _ hx => eval_walk_fixes A C (le_refl j) true (s a) hx
    rw [show 2^j * (60 * L * r) = 15 * (2^j * (2*L*r)) + 15 * (2^j * (2*L*r)) by ring]
    exact leaf_of_flat ball hn hη he hq (wordMass_nonneg hp 15) (wordMass_total h1 15)
      (two_letters (U j) hn he hq (size j hj))
      (product_cost ball one (single_cost ball one ha hc hs j) 15)
      (wordPerm_fix fixes 15) (flat j hj)
  have route := routes_of_tree ball (pins_mono A C) size loops
    (fun j hj => (laws j hj).routes (by positivity) hsmall) tree (i := 0) (by simp)
  exact (route.mono ball (by simpa using price)).volume

set_option exponentiation.threshold 1024 in
/-- The two-letter estimate and fresh loops give falling-factorial volume.
The coefficient 120 counts the expansion bound, fifteen iterations,
two paths to a common image and the rounded tree depth. -/
theorem volume {s : W → List Bool} {p : W → ℝ} {U : ℕ → Finset α} {η : ℝ}
    (ball : Budget B) (one : 1 ∈ B 0) (ha : A ∈ B r) (hc : C ∈ B r)
    (hn : 2 ≤ deg) (hk : 16^512 ≤ k) (hη : 0 ≤ η) (he : η ≤ 1 / 18200)
    (hq : (q:ℝ) ≤ η * deg) (hsmall : k * (204 * η) < 1)
    (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) (hs : ∀ a, (s a).length ≤ L)
    (size : ∀ j ≤ turns k, (U j)ᶜ.card ≤ q)
    (fresh : ∀ j < turns k, ∃ Z : Finset α, k ≤ Z.card ∧ ∀ x ∈ Z,
      x ∈ U j ∧ A x = x ∧ A (stage A C j x) = stage A C j x ∧ stage A C j x ≠ x)
    (flat : ∀ j ≤ turns k, ∀ x ∈ U j, ∀ y ∈ U j, x ≠ y →
      FlatPair deg η (wordMass p 15) (wordPerm (single A C s j) 15) x y) :
    (U 0).card.descFactorial k ≤ Nat.card ↥(B (120 * k^3 * L * r)) := by
  refine volume_tree ball one ha hc hn (tree_large hk) ?_ hη he hq hsmall hp h1 hs size fresh flat
  have hp' : 1 ≤ k := (Nat.one_le_pow 512 16 (by decide)).trans hk
  calc
    _ ≤ k * (2*k^2) * (60 * L * r) := by gcongr; exact depth_cost hp'
    _ = _ := by ring

def pairsIn (U : Finset α) : Finset (Pair α) :=
  univ.filter fun s => s.1.1 ∈ U ∧ s.1.2 ∈ U
set_option exponentiation.threshold 1024 in
/-- The same result from a bound on the kernel of a single walk. -/
theorem kernel_volume {s : W → List Bool} {p : W → ℝ} {U : ℕ → Finset α}
    {K : ℕ → Pair α → Pair α → ℝ} {η ε : ℝ}
    (ball : Budget B) (one : 1 ∈ B 0) (ha : A ∈ B r) (hc : C ∈ B r)
    (hn : 2 ≤ deg) (hk : 16^512 ≤ k) (hη : 0 ≤ η) (he : η ≤ 1 / 18200)
    (hq : (q:ℝ) ≤ η * deg) (hsmall : k * (204 * η) < 1)
    (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) (hs : ∀ a, (s a).length ≤ L)
    (size : ∀ j ≤ turns k, (U j)ᶜ.card ≤ q)
    (fresh : ∀ j < turns k, ∃ Z : Finset α, k ≤ Z.card ∧ ∀ x ∈ Z,
      x ∈ U j ∧ A x = x ∧ A (stage A C j x) = stage A C j x ∧ stage A C j x ≠ x)
    (bound : ∀ j ≤ turns k, KernelBound (pairsIn (U j)) (K j) (deg * (deg-1)) ε η)
    (dom : ∀ j ≤ turns k, ∀ x y, K j x y ≤ pairLaw p (single A C s j) x y)
    (hdecay : (2 * ε ^ 2)^14 ≤ 1 / (deg * (deg - 1))) (hgap : 4 * ε ^ 2 ≤ η ^ 2) :
    (U 0).card.descFactorial k ≤ Nat.card ↥(B (120 * k^3 * L * r)) := by
  apply volume ball one ha hc hn hk hη he hq hsmall hp h1 hs size fresh
  intro j hj x hx y hy hxy
  apply flat_of_kernel hp (bound j hj) (dom j hj) hdecay hgap (s := ⟨(x,y),hxy⟩)
  exact mem_filter.mpr ⟨mem_univ _, hx, hy⟩

end Six.NestRouting
