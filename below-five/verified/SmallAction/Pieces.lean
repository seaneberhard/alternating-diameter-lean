import Maximal.Ambient

/-!
# Keeping a small kernel while choosing just one orbit

Intersect two large normal subgroups at a time, or equivalently
take a large normal subgroup of least order. Some orbit has kernel
which misses this subgroup.
-/
open Subgroup MulAction Finset
open scoped Classical
noncomputable section
namespace SparseAction
universe u v
variable {G : Type u} [Group G] {Ω : Type v} [MulAction G Ω]
  {X Y W : Set Ω} {J H N R S P : Subgroup G} {x y : Ω} {b k F : ℕ}

def stable (H : Subgroup G) (X : Set Ω) := ∀ g ∈ H, ∀ y ∈ X, g • y ∈ X

def kernel (H : Subgroup G) (X : Set Ω) : Subgroup G where
  carrier := {g | g ∈ H ∧ ∀ x ∈ X, g • x = x}
  one_mem' := ⟨H.one_mem,fun _ _ => one_smul _ _⟩
  mul_mem' := by
    rintro g h ⟨a,s⟩ ⟨b,t⟩
    exact ⟨H.mul_mem a b,fun x hx => by rw [mul_smul,t x hx,s x hx]⟩
  inv_mem' := by
    rintro g ⟨a,s⟩
    refine ⟨H.inv_mem a,fun x hx => ?_⟩
    exact (congrArg (g⁻¹ • ·) (s x hx).symm).trans (inv_smul_smul g _)

theorem stable.sub (h : stable H Y) (le : N ≤ H) : stable N Y :=
  fun g hg => h g (le hg)

theorem stable.orbit_sub (h : stable H Y) (m : x ∈ Y) : orbit H x ⊆ Y := by
  rintro y ⟨g,rfl⟩
  exact h _ g.property _ m

theorem orbital_stable (H : Subgroup G) (x : Ω) : stable H (orbit H x) :=
  fun g hg _ hz => mem_orbit_of_mem_orbit (⟨g,hg⟩:H) hz

theorem kernel_le (H : Subgroup G) (X : Set Ω) : kernel H X ≤ H := fun _ h => h.1

theorem kernel_sub (h : N ≤ H) (Y : Set Ω) : kernel N Y ≤ kernel H Y :=
  fun _ u => ⟨h u.1,u.2⟩

theorem kernel_normal (h : stable H Y) : H ≤ normalizer (kernel H Y : Set G) := by
  apply le_normalizer_iff.mpr
  intro g hg t ht
  refine ⟨H.mul_mem (H.mul_mem hg ht.1) (H.inv_mem hg),?_⟩
  intro y hy
  rw [mul_smul,mul_smul,ht.2 _ (h _ (H.inv_mem hg) y hy),smul_inv_smul]

variable [Finite G]

theorem threshold_ge (pos : 1 ≤ b) (k : ℕ) : b ≤ threshold b k := by
  have t : 0 < (b*b)^k := Nat.pow_pos (Nat.mul_pos pos pos)
  exact (Nat.le_mul_of_pos_left _ pos).trans ((Nat.le_mul_of_pos_left _ t).trans
    (Nat.le_mul_of_pos_left _ t))

theorem least_normal (u : Bounds G b) (room : b*b < 2^(k+1)) (big : threshold b k < Nat.card H) :
    ∃ P : Subgroup G, b < Nat.card P ∧
      ∀ R : Subgroup G, R ≤ H → H ≤ normalizer (R:Set G) → b < Nat.card R → P ≤ R := by
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let V := univ.filter fun R : Subgroup G => R ≤ H ∧ H ≤ normalizer (R:Set G) ∧ b < Nat.card R
  have hm : H ∈ V := mem_filter.mpr
    ⟨mem_univ _,le_rfl,H.le_normalizer,(threshold_ge u.pos k).trans_lt big⟩
  obtain ⟨P,hp,least⟩ := exists_min_image V (fun R => Nat.card R) ⟨H,hm⟩
  obtain ⟨sub,norm,p⟩ := (mem_filter.mp hp).2
  refine ⟨P,p,?_⟩
  intro R le nR r
  have j : (P ⊓ R : Subgroup G) ∈ V :=
    mem_filter.mpr ⟨mem_univ _,inf_le_left.trans sub,
      (le_inf norm nR).trans inf_normalizer_le_normalizer_inf,u.intersection room big sub le norm nR p r⟩
  by_contra bad
  have lt : (P ⊓ R : Subgroup G) < P :=
    lt_of_le_of_ne inf_le_left (fun eq => bad (eq.ge.trans inf_le_right))
  exact (card_lt_of_lt lt).not_ge (least _ j)

theorem choose_orbit (u : Bounds G b) (room : b*b < 2^(k+1))
    (big : threshold b k < Nat.card H) (small : Nat.card (kernel H X) ≤ b) :
    ∃ x ∈ X, Nat.card (kernel H (orbit H x)) ≤ b := by
  obtain ⟨P,large,h⟩ := least_normal u room big
  by_contra! no
  have bound := h H le_rfl H.le_normalizer ((threshold_ge u.pos k).trans_lt big)
  have sub : P ≤ kernel H X := by
    intro g hg
    refine ⟨bound hg,fun x hx => ?_⟩
    have mem := h _ (kernel_le _ _) (kernel_normal (orbital_stable H x)) (no x hx) hg
    exact mem.2 _ (mem_orbit_self x)
  exact large.not_ge ((card_le_of_le sub).trans small)

#print axioms choose_orbit
end SparseAction
end
