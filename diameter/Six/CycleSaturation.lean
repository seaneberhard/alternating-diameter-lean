import Six.NestGraph

/-! Saturation of the degree count, paper.tex 1879–1884.
If the full 6b upper bound on heavy incidences is attained, every
component has degree either two or three. -/
noncomputable section
open Equiv Finset Classical
namespace Six.CycleSaturation
open NestGraph NestDiagram NestPattern NestBranch

section
variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem small (f : X → Y) (hf : Function.Surjective f)
    (neighbor : ∀ x, ∃ y, x ≠ y ∧ f x = f y)
    (eq : (heavy f).card + 6 * Fintype.card Y = 3 * Fintype.card X) :
    ∀ y, (fibre f y).card ≤ 3 := by
  have deg (y : Y) : 2 ≤ (fibre f y).card := by
    obtain ⟨x,rfl⟩ := hf y
    obtain ⟨z,hz,he⟩ := neighbor x
    exact one_lt_card.mpr ⟨x,by simp [fibre],z,by simp [fibre,he],hz⟩
  have atY (y : Y) : ((heavy f).filter (fun x => f x = y)).card + 6 ≤
      3 * (univ.filter (fun x => f x = y)).card := by
    by_cases hi : 3 ≤ (fibre f y).card
    · have hle := card_le_card (filter_subset_filter (fun x => f x = y) (subset_univ (heavy f)))
      unfold fibre at hi
      omega
    · have he : ((heavy f).filter (fun x => f x = y)) = ∅ := by
        ext x
        simp only [mem_filter,heavy,mem_univ,true_and,notMem_empty,iff_false]
        rintro ⟨h,rfl⟩
        exact hi h
      rw [he,card_empty]
      have h := deg y
      unfold fibre at h
      omega

  intro y
  by_contra! h
  have sum := sum_lt_sum (s := univ) (fun z _ => atY z) ⟨y,mem_univ _,by
    have hle := card_le_card (filter_subset_filter (fun x => f x = y) (subset_univ (heavy f)))
    unfold fibre at h
    omega⟩
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_comm _ 6,← Finset.mul_sum,
    ← card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x)),
    ← card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x)), card_univ] at sum
  exact sum.ne eq

end
variable {q r : ℕ} [NeZero q] (s : Script q) (P : Pattern r q)

private theorem cap (real : Realised s P) (c : Bool)
    (eq : (heavy (comp s P c)).card + 6 * vertices (rules s P c) = 3 * E P) :
    ∀ y, (fibre (comp s P c) y).card ≤ 3 := by
  have : Finite (Quot (adj (rules s P c))) :=
    Finite.of_surjective (comp s P c) Quot.mk_surjective
  let := Fintype.ofFinite (Quot (adj (rules s P c)))
  rw [vertices,Nat.card_eq_fintype_card] at eq
  apply small (comp s P c) Quot.mk_surjective _ (by rwa [Fintype.card_fin])
  intro i
  obtain ⟨x,rfl⟩ := onto P i
  by_cases hc : colour s x = c
  · refine ⟨index P (prev x), (move s P real x).symm,?_⟩
    rw [← hc]
    exact (edge s P x).symm
  · have he : colour s (nxt x) = c := by
      have b := s.alternates (prev x).2
      change s.colour (prev x).2 ≠ c at hc
      rw [show (prev x).2 + 1 = x.2 by simp [prev]] at b
      simp only [colour,prev_nxt,b]
      revert hc
      cases s.colour (prev x).2 <;> cases c <;> decide
    have mv := move s P real (nxt x)
    have ed := edge s P (nxt x)
    rw [prev_nxt] at mv ed
    rw [he] at ed
    exact ⟨index P (nxt x),mv,ed⟩


theorem degree (real : Realised s P) (h : (H s P).card = 6 * excess s P)
    (c : Bool) (i : Fin (E P)) : (fibre (comp s P c) (comp s P c i)).card ≤ 3 := by
  have a := many s P real false
  have b := many s P real true
  have e := volume s P real
  unfold V at e
  have hu := (card_union_le (high s P false) (high s P true)).trans
    (Nat.add_le_add (card_image_le (s := heavy (comp s P false)))
      (card_image_le (s := heavy (comp s P true))))
  unfold H at h
  exact cap s P real c (by cases c <;> omega) _

end Six.CycleSaturation
end
