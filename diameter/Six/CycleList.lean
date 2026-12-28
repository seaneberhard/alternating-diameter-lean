import Reduction.Laws
import Six.CycleLift
import Six.CycleRootThreshold
import Six.CycleFilter
import Six.CycleRead

/-!
# The two finite list estimates for a bounded interval of powers

Paper, lines 177–197. We use the word balls, action on tuples, colours, lists
and centralisers from Reduction.Laws. Only the first n powers must fit in the
initial ball. The two applications share the same count of conjugate roots.
-/

noncomputable section
open Vtlean.NonVN Babai Babai.Alt Equiv Finset
namespace Six.CycleList

variable {n d b j M D : ℕ} {S : Finset (A n)} {u : A n} {r s t R : ℝ}

def view (Y : Finset (A n)) : Finset (Perm (Fin n)) := Y.image Subtype.val

@[simp] lemma card_view (Y : Finset (A n)) : (view Y).card = Y.card :=
  card_image_of_injective _ Subtype.val_injective

def conjugates (Y : Finset (A n)) (v : A n) : Finset (A n) :=
  Y.image fun g => g * v * g⁻¹

lemma view_conj (Y : Finset (A n)) (v : A n) :
    CycleLift.orbit (view Y) v.val = view (conjugates Y v) := by
  unfold CycleLift.orbit view conjugates
  rw [image_image, image_image]
  rfl

lemma view_commuters (S : Finset (A n)) (s : ℝ) (v : A n) :
    ((view (ball S s)).filter fun z => z * v.val = v.val * z) =
      view (commuters S s v) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨w, mem_commuters.mpr ⟨hw, Subtype.ext he⟩, rfl⟩
  intro hz
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
  obtain ⟨hw, he⟩ := mem_commuters.mp hw
  exact mem_filter.mpr ⟨mem_image_of_mem _ hw, congrArg Subtype.val he⟩

def TightAt (S : Finset (A n)) (s : ℝ) (D : ℕ) : Prop :=
  ∀ g ∈ ball S s, g ≠ 1 → (fixed g).card ≤ D

/-- Data at radius r for the original power u and the filtered power u^b. -/
structure Setup (S : Finset (A n)) (u : A n) (r : ℝ) (b j M D : ℕ) : Prop where
  size : 0 < n
  rad : 0 ≤ r
  cap : n ≤ 2 ^ j
  gap : n * D < M ^ 2
  power : ∀ i : ℕ, 0 < i → i ≤ n → u ^ i ∈ ball S r
  marks : ∀ p : ℕ, p.Prime → M ≤ (CycleRoots.mark ((u ^ b).val) p).card

lemma conj_mem {v g : A n} (hr : 0 ≤ r) (hs : 0 ≤ s) (hv : v ∈ ball S r)
    (hg : g ∈ ball S s) : g * v * g⁻¹ ∈ ball S (s + r + s) :=
  mem_ball_mul (add_nonneg hs hr) hs (mem_ball_mul hs hr hg hv) (mem_ball_inv hg)

theorem Setup.separated (pr : Setup S u r b j M D) (hrs : r ≤ s)
    (sep : TightAt S (14 * s) D) {Y : Finset (A n)} (hY : Y ⊆ ball S (3 * s)) (hd : d ≤ n) :
    CycleLift.ConjSeparated (view Y) u.val d D := by
  have hr := pr.rad
  have hs := hr.trans hrs
  intro i hi hid v hv w hw hne
  rw [← Subgroup.coe_pow, view_conj] at hv hw
  have sub : conjugates Y (u ^ i) ⊆ ball S (7 * s) := by
    intro z hz
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hz
    apply ball_mono (by linarith : 3*s + r + 3*s ≤ 7*s)
    exact conj_mem hr (by positivity) (pr.power i hi (hid.trans hd)) (hY hg)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hw
  have hball : c⁻¹ * a ∈ ball S (14 * s) := by
    rw [show 14 * s = 7 * s + 7 * s by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv (sub hc)) (sub ha)
  refine (card_le_card ?_).trans (sep _ hball fun h => hne
    (congrArg Subtype.val (inv_mul_eq_one.mp h).symm))
  intro x hx
  exact mem_fixed.mpr (c.val.symm_apply_eq.mpr (mem_filter.mp hx).2)

/-- Number of conjugating words, for arbitrary subsets of the 3s-ball. -/
theorem Setup.conjugators (pr : Setup S u r b j M D) (hrs : r ≤ s)
    (sep : TightAt S (14 * s) D) {Y : Finset (A n)} (hY : Y ⊆ ball S (3 * s))
    (hd : 0 < d) (hdn : d ≤ n) :
    Y.card ≤ (commuters S (6 * s) (u ^ b)).card *
      ((n ^ 2) ^ j * (conjugates Y (u ^ d)).card) := by
  have hs := pr.rad.trans hrs
  have diff : ∀ g ∈ view Y, ∀ h ∈ view Y, g⁻¹ * h ∈ view (ball S (6 * s)) := by
    intro g hg h hh
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hg
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hh
    refine mem_image.mpr ⟨a⁻¹ * c, ?_, rfl⟩
    rw [show 6 * s = 3 * s + 3 * s by ring]
    exact mem_ball_mul (by positivity) (by positivity) (mem_ball_inv (hY ha)) (hY hc)
  have h := CycleLift.conjugators_le (b := b) (u := u.val)
    (by simpa using pr.size) (by simpa using pr.gap) hd (hdn.trans pr.cap)
    (by simpa only [Subgroup.coe_pow] using pr.marks) (pr.separated hrs sep hY hdn) diff
  rw [← Subgroup.coe_pow, ← Subgroup.coe_pow, view_conj, view_commuters, card_view,
    card_view, card_view, Fintype.card_fin] at h
  exact h

open Classical in
def stabilizers {X : Type*} [MulAction (A n) X] (S : Finset (A n)) (s : ℝ) (x : X) :=
  (ball S s).filter fun g => g • x = x

/-- Use u^d to constrain the images and u^b for the commuting words.
This is the point where d can exceed ⌊n/b⌋. -/
theorem Setup.stab_step (pr : Setup S u r b j M D) (hrs : r ≤ s)
    (sep : TightAt S (14 * s) D) (hd : 0 < d) (hdn : d ≤ n)
    {X : Type*} [MulAction (A n) X] (x : X) {L : Finset X}
    (hL : L ⊆ reachable S x r) (hfix : ∀ y ∈ L, (u ^ d) • y = y) :
    (stabilizers S s x).card * L.card ≤
      (stabilizers S (2 * s + 3 * r) x).card * (commuters S (6 * s) (u ^ b)).card *
        (n ^ 2) ^ j := by
  classical
  have hr := pr.rad
  have hs := hr.trans hrs
  let Y := (ball S (s + r)).filter fun g => g⁻¹ • x ∈ L
  have hY : Y ⊆ ball S (3 * s) :=
    (filter_subset _ _).trans (ball_mono (by linarith : s + r ≤ 3 * s))
  have lo : (stabilizers S s x).card * L.card ≤ Y.card := by
    refine mul_card_image_le_card_of_maps_to (s := Y) (f := fun g => g⁻¹ • x)
      (fun _ hy => (mem_filter.mp hy).2) _ ?_
    intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_reachable.mp (hL hy)
    apply card_le_card_of_injOn (fun h => h⁻¹ * g⁻¹) _ ?_
    · intro h hh
      obtain ⟨hb, hx⟩ := mem_filter.mp hh
      have he : (h⁻¹ * g⁻¹)⁻¹ • x = g • x := by rw [mul_inv_rev, inv_inv, inv_inv, mul_smul, hx]
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_ball_mul hs hr (mem_ball_inv hb) (mem_ball_inv hg), he.symm ▸ hy⟩, he⟩
    intro a _ c _ e
    exact inv_injective (mul_right_cancel e)
  have sub : conjugates Y (u ^ d) ⊆ stabilizers S (2 * s + 3 * r) x := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hv
    obtain ⟨hb, hx⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨?_, ?_⟩
    · rw [show 2 * s + 3 * r = (s + r) + r + (s + r) by ring]
      exact conj_mem hr (add_nonneg hs hr) (pr.power _ hd hdn) hb
    rw [mul_smul, mul_smul, hfix _ hx, smul_inv_smul]
  refine (lo.trans (pr.conjugators hrs sep hY hd hdn)).trans ?_
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card sub))).trans_eq (by ac_rfl)

/-- Specialization to the list of tuple images in the original period class. -/
theorem Setup.list_step (pr : Setup S u r b j M D) (hrs : r ≤ s)
    (sep : TightAt S (14 * s) D) (hd : 0 < d) (hdn : d ≤ n) {l : ℕ} (T : Fin l → Fin n) :
    (stabilizers S s T).card * (listImages S r T (colour u d)).card ≤
      (stabilizers S (2 * s + 3 * r) T).card * (commuters S (6 * s) (u ^ b)).card *
        (n ^ 2) ^ j := by
  refine pr.stab_step hrs sep hd hdn T (filter_subset _ _) ?_
  intro y hy
  exact funext fun i => mem_fixed.mp (colour_fixed (dvd_refl d) ((mem_filter.mp hy).2 i))

open CycleRead

/-- Remaining probability estimates in the reading argument, with the tests
themselves specified and the masks supported on the initial ball. -/
structure Reading (S : Finset (A n)) (w v : A n) (r s t : ℝ) (N T h score : ℕ)
    (P : Finset (Masks (Fin n))) (q : Masks (Fin n) → ℝ) : Prop where
  supported : ∀ m ∈ P, m.1 ∈ view (ball S r) ∧ m.2 ∈ view (ball S r)
  nonneg : ∀ m ∈ P, 0 ≤ q m
  pos : 0 < ∑ m ∈ P, q m
  first : ∀ a ∈ view (commuters S (6*s) w), ∀ c ∈ view (commuters S (6*s) w),
    ∀ z ∈ view (conjugates (ball S t) v), ∀ x, T < period w x → period w x ≤ N →
      19 * (∑ m ∈ P, q m) ≤ 20 * mass P q (fun m =>
        ∀ y, firstTest (view (commuters S (6*s) w)) w.val N T h score m.2
          (word m (a,c,z)) x y ↔ y = c x)
  second : ∀ a ∈ view (commuters S (6*s) w), ∀ c ∈ view (commuters S (6*s) w),
    ∀ z ∈ view (conjugates (ball S t) v), ∀ x, T < period w x → period w x ≤ N →
      19 * (∑ m ∈ P, q m) ≤ 20 * mass P q (fun m =>
        ∀ y, secondTest (view (commuters S (6*s) w)) w.val T
          (word m (a,c,z) * (m.2 * c)⁻¹) x y ↔ y = a x)

variable {N T h score : ℕ} {P : Finset (Masks (Fin n))} {q : Masks (Fin n) → ℝ}

theorem Setup.read (pr : Setup S u r b j M D)
    (hrs : r ≤ s) (hst : s ≤ t) (sep : TightAt S (14 * t) D) (hsmall : 5 * D ≤ n)
    (hd : 0 < d) (hdn : d ≤ n)
    (hg : 9 * n ≤ 10 * (univ.filter fun x => T < period (u^b) x ∧ period (u^b) x ≤ N).card)
    (tests : Reading S (u^b) (u^d) r s t N T h score P q) :
    (commuters S (6*s) (u^b)).card ^ 2 * (conjugates (ball S t) (u^d)).card ≤
      2 * (ball S (12*s + 2*t + 4*r)).card := by
  have : Nonempty (Fin n) := ⟨⟨0, pr.size⟩⟩
  have hr := pr.rad
  have hs := hr.trans hrs
  have ht := hs.trans hst
  have hs' : CycleRead.Separated (view (commuters S (6*s) (u^b))) := by
    intro a ha c hc hne
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
    have hball : a'⁻¹ * c' ∈ ball S (14*t) :=
      ball_mono (by linarith : 6*s + 6*s ≤ 14*t)
        (mem_ball_mul (by positivity) (by positivity) (mem_ball_inv (mem_commuters.mp ha').1)
          (mem_commuters.mp hc').1)
    rw [Fintype.card_fin]
    refine (Nat.mul_le_mul_left 5 ((card_le_card ?_).trans (sep _ hball ?_))).trans hsmall
    · exact fun _ hx => mem_fixed.mpr (mem_filter.mp hx).2
    exact fun e => hne (congrArg Subtype.val (inv_mul_eq_one.mp e))
  rw [← card_view (commuters _ _ _), ← card_view (conjugates _ _), ← card_view (ball _ _)]
  refine read_card_of_tests hs' tests.nonneg tests.pos (u^b).val N T h score
    (by rw [Fintype.card_fin]; exact hg) ?_ tests.first tests.second
  intro m hm a ha c hc z hz
  obtain ⟨W, hW, eW⟩ := mem_image.mp (tests.supported m hm).1
  obtain ⟨V, hV, eV⟩ := mem_image.mp (tests.supported m hm).2
  obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
  obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
  obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
  obtain ⟨g, hg', rfl⟩ := mem_image.mp hz'
  have hz := conj_mem hr ht (pr.power _ hd hdn) hg'
  refine mem_image.mpr ⟨a' * V * c' * (W * (g * u ^ d * g⁻¹) * W⁻¹), ?_, ?_⟩
  · rw [show 12*s + 2*t + 4*r = 6*s + r + 6*s + (r + (t+r+t) + r) by ring]
    exact mem_ball_mul (by positivity) (by positivity)
      (mem_ball_mul (by positivity) (by positivity)
        (mem_ball_mul (by positivity) hr (mem_commuters.mp ha').1 hV) (mem_commuters.mp hc').1)
      (conj_mem (by positivity) hr hz hW)
  unfold word
  rw [← eW, ← eV]
  rfl

/-- The edge estimate before taking logarithms. The factor 2 here suffices
in place of the paper's looser factor n². -/
theorem Setup.commuter_step (pr : Setup S u r b j M D)
    (hrs : r ≤ s) (hst : s ≤ t) (sep : TightAt S (14 * t) D) (hsmall : 5 * D ≤ n)
    (hd : 0 < d) (hdn : d ≤ n)
    (hg : 9 * n ≤ 10 * (univ.filter fun x => T < period (u^b) x ∧ period (u^b) x ≤ N).card)
    (tests : Reading S (u^b) (u^d) r s t N T h score P q) :
    (commuters S (6*s) (u^b)).card ^ 2 * (ball S t).card ≤
      2 * (n ^ 2) ^ j * (commuters S (6*t) (u^b)).card *
        (ball S (12*s + 2*t + 4*r)).card := by
  have ht := (pr.rad.trans hrs).trans hst
  have count := pr.conjugators (hrs.trans hst) sep
    (ball_mono (S := S) (by linarith : t ≤ 3*t)) hd hdn
  have read := pr.read hrs hst sep hsmall hd hdn hg tests
  refine (Nat.mul_le_mul_left _ count).trans ?_
  exact le_trans (le_of_eq (by ac_rfl))
    ((Nat.mul_le_mul_left ((commuters S (6*t) (u^b)).card * (n ^ 2) ^ j) read).trans_eq
      (by ac_rfl))

end Six.CycleList
end
