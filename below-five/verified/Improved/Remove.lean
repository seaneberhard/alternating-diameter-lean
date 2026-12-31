import GroupDiameter.TwistedTraces

/-!
# Removing a family of cycles from a coordinate permutation

The coordinates may be any finite set. We keep track of which letters
on the permutation side are used to complete the tuple. Throughout this
part a shuffle means a permutation of the coordinate indices.
-/
noncomputable section
open Equiv Equiv.Perm GroupDiameter Finset
open Real (rpow_le_rpow_of_exponent_le rpow_pos_of_pos log exp)
namespace Diameter250.Shuffle
variable {α β γ ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
variable {n t j h s m b ℓ : ℕ} {ν : Law (Perm (Fin n))}

def copies (s : ℕ) (ρ : Perm α) : Perm (Fin s × α) := Equiv.prodCongr (.refl _) ρ

lemma copies_count (σ : Perm (Fin n)) (ρ : Perm α) :
    #(rearranged σ (copies s ρ)) ≤ #(rearranged σ ρ) ^ s := by
  let restrict (x : (Fin s × α) ↪ Fin n) (i : Fin s) : α ↪ Fin n :=
    ⟨fun a => x (i,a), fun _ _ h => (Prod.mk.inj (x.injective h)).2⟩
  apply le_trans (card_le_card_of_injOn (s:=rearranged σ (copies s ρ))
    (t:=(univ : Finset (Fin s)).pi (fun _ => rearranged σ ρ))
    (fun x i _ => restrict x i) ?_ ?_)
  · simp [card_pi]
  · exact fun x hx => mem_pi.mpr (fun i _ =>
      mem_rearranged.mpr (fun a => mem_rearranged.mp hx (i,a)))
  · intro x _ y _ he
    apply Function.Embedding.ext
    rintro ⟨i,a⟩
    exact congrArg (fun f => f i (mem_univ i) a) he

lemma cycle_count (σ : Perm (Fin n)) (π : Perm α) :
    #(rearranged σ π) ≤ n ^ π.numCycles := by
  classical
  let I := Quotient (SameCycle.setoid π)
  let _ : Fintype I := Fintype.ofFinite I
  let restrict (x : α ↪ Fin n) (i : I) := x i.out
  apply le_trans (card_le_card_of_injOn (s:=rearranged σ π)
    (t:= (univ : Finset (I → Fin n))) restrict (fun _ _ => mem_univ _) ?_)
  · simp only [card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [numCycles_eq_card_quotient,← Nat.card_eq_fintype_card]
  intro x hx y hy he
  ext a
  let i : I := Quotient.mk _ a
  have hi : π.SameCycle i.out a := Quotient.mk_out (s:=SameCycle.setoid π) a
  obtain ⟨k,hk⟩ := hi.exists_nat_pow_eq
  have along {x : α ↪ Fin n} (hx : x ∈ rearranged σ π) :
      x ((π ^ k) i.out) = (σ ^ k) (x i.out) :=
    Function.Semiconj.iterate_right (fun a => (mem_rearranged.mp hx a).symm) k i.out
  have h : x i.out = y i.out := congrFun he i
  rw [← hk,along hx,along hy,h]

/-- Remove an invariant embedded set. The bound is uniform in the
permutation of the letters, including when the complement is empty. -/
lemma remove (π : Perm ι) (ρ : Perm α) (e : α ↪ ι)
    (he : ∀ a, π (e a) = e (ρ a)) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (τ : Perm β),
      Fintype.card β + Fintype.card α = Fintype.card ι ∧
      ∀ σ : Perm (Fin n), #(rearranged σ π) ≤ #(rearranged σ ρ) * #(rearranged σ τ) := by
  classical
  let U := Set.range e
  let β := {i : ι // i ∉ U}
  have hi (i : ι) : π i ∉ U ↔ i ∉ U := by
    apply not_congr
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨ρ.symm a, π.injective (by rw [he,apply_symm_apply,ha])⟩
    · rintro ⟨a,rfl⟩
      exact ⟨ρ a, (he a).symm⟩
  let τ := π.subtypePerm (p:=fun x => x ∉ U) hi
  refine ⟨β,inferInstance,inferInstance,τ,?_,?_⟩
  · unfold β
    rw [Fintype.card_subtype_compl]
    have h : Fintype.card {x : ι // x ∈ U} = Fintype.card α :=
      (Fintype.card_congr (Equiv.ofInjective e e.injective)).symm
    rw [h]
    exact Nat.sub_add_cancel (Fintype.card_le_of_embedding e)
  intro σ
  rw [← card_product]
  let f : β ↪ ι := .subtype _
  refine card_le_card_of_injOn (fun x => (e.trans x, f.trans x)) ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_rearranged.mpr (fun a =>
      (mem_rearranged.mp hx (e a)).trans (congrArg x (he a))),
      mem_rearranged.mpr (fun i => mem_rearranged.mp hx i.val)⟩
  intro x _ y _ same
  apply Function.Embedding.ext
  intro i
  by_cases h : i ∈ U
  · obtain ⟨a,rfl⟩ := h
    exact congrArg (fun p => p.1 a) same
  exact congrArg (fun p => p.2 ⟨i,h⟩) same

end Diameter250.Shuffle
