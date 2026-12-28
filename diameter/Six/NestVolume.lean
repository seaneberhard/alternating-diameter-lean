import Six.NestPower
import Six.NestRouting
import Six.NestKernel
import Six.NestScales

/-!
# Word volume from two conjugates

Lines 939–995 and 1011–1033. A letter belongs to the admissible domain
precisely when the retained one-letter row has small loss.
-/

noncomputable section
open Finset Equiv Real
open Six.NestTree Six.NestChain Six.NestLoss Six.NestRouting Six.NestScales Six.NestKernel

namespace Six.NestVolume

variable {α W : Type*} [Fintype α] [DecidableEq α] [Fintype W]
variable {A C : Perm α} {r L k : ℕ} {s : W → List Bool} {p : W → ℝ} {η ε : ℝ}

local notation "deg" => (Fintype.card α : ℝ)

def keep (A C : Perm α) (s : W → List Bool) (i : ℕ) (a : W) :=
  Retained A C (Six.NestChain.walk i true (s a))

def oneKernel (A C : Perm α) (s : W → List Bool) (p : W → ℝ) (i : ℕ) :=
  singleK p (single A C s i) (keep A C s i)

def twoKernel (A C : Perm α) (s : W → List Bool) (p : W → ℝ) (i : ℕ) :=
  pairK p (single A C s i) (keep A C s i)

def domain (A C : Perm α) (s : W → List Bool) (p : W → ℝ) (η : ℝ) (i : ℕ) :=
  goodLetters deg η (oneKernel A C s p i)

def fresh (A C : Perm α) (s : W → List Bool) (p : W → ℝ) (η : ℝ) (i : ℕ) :=
  (domain A C s p η i).filter fun x =>
    A x = x ∧ A (stage A C i x) = stage A C i x ∧ stage A C i x ≠ x


set_option exponentiation.threshold 1024 in
theorem of_bounds {B : ℕ → Set (Perm α)} (ball : Budget B) (one : 1 ∈ B 0)
    (ha : A ∈ B r) (hc : C ∈ B r)
    (scale : Scales deg ε η) (hk : 16^512 ≤ k) (hk' : k ≤ ⌈deg ^ (0.0305:ℝ)⌉₊)
    (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) (hs : ∀ a, (s a).length ≤ L)
    (size : ∀ j ≤ turns k, ((domain A C s p η j)ᶜ.card:ℝ) ≤ η * deg)
    (loops : ∀ j < turns k, k ≤ (fresh A C s p η j).card)
    (hsq : ∀ j ≤ turns k,
      (∑ x, ∑ y, (twoKernel A C s p j x y - 1 / (deg * (deg - 1))) ^ 2) ≤ ε ^ 2) :
    (domain A C s p η 0).card.descFactorial k ≤ Nat.card ↥(B (120 * k^3 * L * r)) := by
  have hq := Nat.floor_le (mul_nonneg scale.pos.le (Nat.cast_nonneg (Fintype.card α)))
  refine kernel_volume (U := domain A C s p η) (K := twoKernel A C s p)
    ball one ha hc scale.degree hk scale.pos.le scale.small hq (scale.routing k hk')
    hp h1 hs ?_ ?_ ?_ ?_ scale.decay scale.gap
  · exact fun j hj => Nat.le_floor (size j hj)
  · exact fun j hj => ⟨_, loops j hj, fun _ hx => mem_filter.mp hx⟩
  · intro j hj
    exact pairBound p _ _ hp h1 (card_pair rfl) (by linarith [scale.degree]) scale.norm
      scale.pos.le (size j hj) (fun _ hx => mem_goodLetters.mp hx) (hsq j hj)
  · exact fun j _ => pairK_dominated p _ _ hp

open Six.NestPower

variable {G : Subgroup (Perm α)} {D : Perm α → ℝ} {R : ℝ}

/-- Radius in multiples of the original cost R. -/
def balls (G : Subgroup (Perm α)) (D : Perm α → ℝ) (R : ℝ) (j : ℕ) : Set (Perm α) :=
  {x | x ∈ G ∧ D x ≤ j * R}

omit [Fintype α] [DecidableEq α] in
lemma budget (c : Cost G D) (hr : 0 ≤ R) : Budget (balls G D R) where
  mono := by
    intro j l hj x hx
    exact ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hr)⟩
  inv := by
    intro j x hx
    exact ⟨G.inv_mem hx.1,(c.inv hx.1).trans hx.2⟩
  mul := by
    intro j l x y hx hy
    refine ⟨G.mul_mem hx.1 hy.1,(c.mul hx.1 hy.1).trans ?_⟩
    rw [Nat.cast_add, add_mul]
    exact add_le_add hx.2 hy.2

omit [Fintype α] [DecidableEq α] in
lemma at_zero (c : Cost G D) : 1 ∈ balls G D R 0 :=
  ⟨G.one_mem,by simp [c.one]⟩

omit [Fintype α] [DecidableEq α] in
lemma short_conjugate (c : Cost G D) {h v : Perm α}
    (hh : h ∈ G) (hw : D h ≤ R) (hv : v ∈ G) (hd : D v ≤ R) :
    v⁻¹ * h * v ∈ balls G D R 3 := by
  have vv := G.inv_mem hv
  have vh := G.mul_mem vv hh
  refine ⟨G.mul_mem vh hv,?_⟩
  rw [Nat.cast_ofNat]
  linarith [c.inv hv,c.mul vv hh,c.mul vh hv]


/-- Uniformly choosing a target in a large domain gives an atom bound of
(2/n)^k. The same inequality suffices for the last volume test. -/
lemma tuples {U : Finset α} (hη : η ≤ 1 / 18200)
    (hu : (Uᶜ.card : ℝ) ≤ η * deg) (hk : (k:ℝ) ≤ 1 + deg / 4) :
    (deg / 2) ^ k ≤ (U.card.descFactorial k : ℝ) := by
  have hcard : (U.card:ℝ) + Uᶜ.card = deg := by exact_mod_cast card_add_card_compl U
  have hsub : (U.card:ℝ) + 1 ≤ ((U.card + 1 - k : ℕ) : ℝ) + k := by
    exact_mod_cast (show U.card + 1 ≤ U.card + 1 - k + k by omega)
  have ht : deg/2 ≤ ((U.card + 1 - k : ℕ) : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (Fintype.card α))]
  apply (pow_le_pow_left₀ (by positivity) ht k).trans
  exact_mod_cast Nat.pow_sub_le_descFactorial U.card k

omit [DecidableEq α] in
lemma size_cap (scale : Scales deg ε η) (hk : k ≤ ⌈deg ^ (0.0305:ℝ)⌉₊)
    (h : 4 ≤ deg ^ (0.9695:ℝ)) : (k:ℝ) ≤ 1 + deg / 4 := by
  have hp : 0 < deg := by linarith [scale.degree]
  have e := mul_le_mul_of_nonneg_left h (rpow_pos_of_pos hp 0.0305).le
  rw [← Real.rpow_add hp, show (0.0305:ℝ) + 0.9695 = 1 by norm_num, Real.rpow_one] at e
  have hh : (k:ℝ) ≤ ⌈deg ^ (0.0305:ℝ)⌉₊ := Nat.cast_le.mpr hk
  linarith [Nat.ceil_lt_add_one (rpow_pos_of_pos hp (0.0305:ℝ)).le]

end Six.NestVolume
