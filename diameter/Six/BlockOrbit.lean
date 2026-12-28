import Six.BlockFibres

/-! Counting in the two-matching estimate of paper.tex 1640–1657.
We conjugate the second matching on all h places, retaining singleton
places throughout. The fibres of the product of the two centralizers
inject into the centralizer of the target permutation. -/

namespace Six.BlockOrbit
open Finset Equiv Equiv.Perm GroupDiameter Babai.Alt Six.WalkCondition Six.BlockFibres
noncomputable section
section Group
variable {G : Type} [Group G] [Fintype G]

abbrev cent (x : G) := Subgroup.centralizer ({x} : Set G)
def prod (a b : G) (p : cent a × cent b) : G := (p.1 : G) * p.2

theorem fibre_card (a b u : G) :
    Nat.card {p : cent a × cent b // prod a b p = u} ≤ Nat.card (cent (a⁻¹ * b)) := by
  classical
  let Y := {p : cent a × cent b // prod a b p = u}
  cases isEmpty_or_nonempty Y with
  | inl he =>
    change Nat.card Y ≤ _
    simp
  | inr he =>
    obtain ⟨r⟩ := he
    have eq (p : Y) : (r.val.1 : G)⁻¹ * (p.val.1 : G) =
        (r.val.2 : G) * (p.val.2 : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
      exact p.property.trans r.property.symm
    have mem (p : Y) : (r.val.1 : G)⁻¹ * (p.val.1 : G) ∈ cent (a⁻¹ * b) := by
      have ha : (r.val.1 : G)⁻¹ * (p.val.1 : G) ∈ cent a :=
        (cent a).mul_mem ((cent a).inv_mem r.val.1.property) p.val.1.property
      have hb : (r.val.1 : G)⁻¹ * (p.val.1 : G) ∈ cent b := by
        rw [eq p]
        exact (cent b).mul_mem r.val.2.property ((cent b).inv_mem p.val.2.property)
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        ((Subgroup.mem_centralizer_singleton_iff.mp ha).inv_right.mul_right
          (Subgroup.mem_centralizer_singleton_iff.mp hb))
    let f : Y → cent (a⁻¹ * b) := fun p => ⟨_, mem p⟩
    apply Nat.card_le_card_of_injective f
    intro p q hpq
    have e : (r.val.1 : G)⁻¹ * (p.val.1 : G) = (r.val.1 : G)⁻¹ * (q.val.1 : G) :=
      congrArg Subtype.val hpq
    have h1 := mul_left_cancel e
    rw [eq p, eq q] at e
    exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext (inv_injective (mul_left_cancel e))))

def avg (F : G → ℝ) (a b : G) : ℝ :=
  (unif G).ex (fun u => F (a⁻¹ * (u * b * u⁻¹)))

/-- Conjugation by a product of centralizer elements gives the requested
cycle type. All other terms in the mean are nonnegative. -/
theorem count (a b : G) (F : G → ℝ) (hpos : ∀ x, 0 ≤ F x)
    (hconj : ∀ u x, F (u * x * u⁻¹) = F x) :
    (Nat.card (cent a) : ℝ) * Nat.card (cent b) * F (a⁻¹ * b) ≤
      (Fintype.card G : ℝ) * Nat.card (cent (a⁻¹ * b)) * avg F a b := by
  classical
  let P := cent a × cent b
  let : Fintype P := Fintype.ofFinite _
  let c (u : G) := (univ.filter (fun p : P => prod a b p = u)).card
  have hc (u : G) : c u ≤ Nat.card (cent (a⁻¹ * b)) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, c] using fibre_card a b u
  have hsum : Nat.card (cent a) * Nat.card (cent b) = ∑ u, c u := by
    rw [← Nat.card_prod]
    change Nat.card P = _
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact card_eq_sum_card_fiberwise (s := univ) (f := prod a b) (t := univ)
      (fun _ _ => mem_univ _)
  let f := fun u : G => F (a⁻¹ * (u * b * u⁻¹))
  have hf (p : P) : f (prod a b p) = F (a⁻¹ * b) := by
    let x : G := p.1
    let y : G := p.2
    have ha : Commute x a := Subgroup.mem_centralizer_singleton_iff.mp p.1.property
    have hb : Commute y b := Subgroup.mem_centralizer_singleton_iff.mp p.2.property
    change F (a⁻¹ * (x * y * b * (x * y)⁻¹)) = _
    rw [mul_assoc x y b, hb.eq, ← mul_assoc x b y, mul_inv_rev, mul_assoc (x * b),
      mul_inv_cancel_left, ← mul_assoc a⁻¹, ← mul_assoc a⁻¹ x b, ← ha.inv_right.eq, mul_assoc x a⁻¹, hconj]
  have hpoint (u : G) :
      (c u : ℝ) * F (a⁻¹ * b) ≤ (Nat.card (cent (a⁻¹ * b)) : ℝ) * f u := by
    by_cases h : c u = 0
    · rw [h, Nat.cast_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (hpos _)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    have he : prod a b p = u := (mem_filter.mp hp).2
    rw [show f u = F (a⁻¹ * b) from he ▸ hf p]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc u)) (hpos _)
  rw [← Nat.cast_mul, hsum, Nat.cast_sum, Finset.sum_mul]
  refine (sum_le_sum (fun u _ => hpoint u)).trans_eq ?_
  rw [← Finset.mul_sum, sum_eq_card_mul_ex_unif f]
  unfold avg
  rw [mul_left_comm, ← mul_assoc]

/-- This average depends only on the two individual conjugacy classes. -/
theorem avg_conj {F : G → ℝ} (hconj : ∀ u x, F (u * x * u⁻¹) = F x)
    {a b a' b' : G} (ha : IsConj a a') (hb : IsConj b b') :
    avg F a' b' = avg F a b := by
  obtain ⟨p, rfl⟩ := isConj_iff.mp ha
  obtain ⟨q, rfl⟩ := isConj_iff.mp hb
  let e := (Equiv.mulLeft p⁻¹).trans (Equiv.mulRight q)
  unfold avg
  rw [← ex_unif_equiv e (fun u => F (a⁻¹ * (u * b * u⁻¹)))]
  apply Law.ex_congr
  intro u
  change _ = F (a⁻¹ * (p⁻¹ * u * q * b * (p⁻¹ * u * q)⁻¹))
  rw [← hconj p (a⁻¹ * (p⁻¹ * u * q * b * (p⁻¹ * u * q)⁻¹))]
  congr 1
  group

end Group

end
end Six.BlockOrbit
