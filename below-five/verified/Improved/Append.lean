import Improved.Remove

/-!
# Appending cycles on fresh letters

A cycle embedding meeting a given tuple is determined by one index on
the cycle and one on the tuple. The coarse bound t m on excluded choices
allows a proof that uses no divisibility facts about cycle counts.
-/
noncomputable section
open Equiv Equiv.Perm GroupDiameter Finset
open Real (rpow_le_rpow_of_exponent_le rpow_pos_of_pos log exp)
namespace Diameter250.Shuffle
variable {α β γ ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
variable {n t j h s m b ℓ : ℕ} {ν : Law (Perm (Fin n))}

def Transitive (ρ : Perm α) : Prop := ∀ a b, ρ.SameCycle a b

def fresh (σ : Perm (Fin n)) (ρ : Perm α) (y : β ↪ Fin n) :=
  (rearranged σ ρ).filter (fun x => ∀ a i, x a ≠ y i)

omit [DecidableEq β] in
lemma available (σ : Perm (Fin n)) {ρ : Perm α} (cyc : Transitive ρ) (y : β ↪ Fin n) :
    #(rearranged σ ρ) ≤ #(fresh σ ρ y) + Fintype.card α * Fintype.card β := by
  let hit := fun p : α × β => (rearranged σ ρ).filter (fun x => x p.1 = y p.2)
  have one (p : α × β) (_ : p ∈ univ) : #(hit p) ≤ 1 := by
    refine card_le_one.mpr ?_
    intro v hv w hw
    obtain ⟨hv,ev⟩ := mem_filter.mp hv
    obtain ⟨hw,ew⟩ := mem_filter.mp hw
    apply Function.Embedding.ext
    intro a
    obtain ⟨k,rfl⟩ := (cyc p.1 a).exists_nat_pow_eq
    have along {x : α ↪ Fin n} (hx : x ∈ rearranged σ ρ) :
        x ((ρ ^ k) p.1) = (σ ^ k) (x p.1) :=
      Function.Semiconj.iterate_right (fun a => (mem_rearranged.mp hx a).symm) k p.1
    rw [along hv,along hw,ev,ew]
  have split : rearranged σ ρ ⊆ fresh σ ρ y ∪ univ.biUnion hit := by
    intro x hx
    by_cases h : ∀ a i, x a ≠ y i
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    push Not at h
    obtain ⟨a,i,hi⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨(a,i),mem_univ _,mem_filter.mpr ⟨hx,hi⟩⟩)
  apply ((card_le_card split).trans (card_union_le _ _)).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  simpa using sum_le_sum one

lemma extend (σ : Perm (Fin n)) (ρ : Perm α) (τ : Perm β) :
    ∑ y ∈ rearranged σ τ, #(fresh σ ρ y) ≤ #(rearranged σ (Perm.sumCongr ρ τ)) := by
  rw [← card_sigma (σ:=fun _ => α ↪ Fin n)]
  let P := (rearranged σ τ).sigma (α:=fun _ => α ↪ Fin n) (fresh σ ρ)
  let F (z : P) : ↥(rearranged σ (Perm.sumCongr ρ τ)) := by
    let y := z.val.fst
    let x := z.val.snd
    have hz := mem_sigma.mp z.property
    have hx := mem_filter.mp hz.2
    refine ⟨⟨Sum.elim x y,Sum.elim_injective.mpr ⟨x.injective,y.injective,hx.2⟩⟩,?_⟩
    apply mem_rearranged.mpr
    rintro (a|b)
    · exact mem_rearranged.mp hx.1 a
    · exact mem_rearranged.mp hz.1 b
  apply card_le_card_of_injective (f:=F)
  intro z z' hz
  have e := congrArg Subtype.val hz
  apply Subtype.ext
  refine Sigma.ext ?_ (heq_of_eq ?_)
  · apply Function.Embedding.ext
    intro i
    exact congrArg (fun f => f (Sum.inr i)) e
  · apply Function.Embedding.ext
    intro a
    exact congrArg (fun f => f (Sum.inl a)) e

lemma one_more {ρ : Perm α} (cyc : Transitive ρ) (τ : Perm β)
    (size : Fintype.card β ≤ t) (σ : Perm (Fin n)) {z : ℝ}
    (enough : Fintype.card α * (t:ℝ) + z ≤ #(rearranged σ ρ)) :
    z * #(rearranged σ τ) ≤ (#(rearranged σ (Perm.sumCongr ρ τ)):ℝ) := by
  have h (y : β ↪ Fin n) (_ : y ∈ rearranged σ τ) : z ≤ (#(fresh σ ρ y) : ℝ) := by
    have a : (#(rearranged σ ρ):ℝ) ≤ #(fresh σ ρ y) + (Fintype.card α:ℝ)*Fintype.card β :=
      by exact_mod_cast available σ cyc y
    linarith only [a,enough,mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr size)
      (Nat.cast_nonneg (Fintype.card α))]
  have total := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_comm] at total
  apply total.trans
  exact_mod_cast extend σ ρ τ

lemma many_more {ρ : Perm α} (cyc : Transitive ρ) (τ : Perm β)
    (size : Fintype.card β + s * Fintype.card α ≤ t) {z : ℝ} (hz : 0 ≤ z) :
    ∃ (γ : Type) (_ : Fintype γ) (_ : DecidableEq γ) (π : Perm γ),
      Fintype.card γ = Fintype.card β + s * Fintype.card α ∧
      ∀ σ : Perm (Fin n), Fintype.card α * (t:ℝ) + z ≤ #(rearranged σ ρ) →
        z^s * #(rearranged σ τ) ≤ (#(rearranged σ π):ℝ) := by
  induction s with
  | zero =>
    refine ⟨β,inferInstance,inferInstance,τ,by simp,?_⟩
    simp
  | succ s ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨γ,fc,dec,π,eq,step⟩ := ih (by omega)
    refine ⟨α ⊕ γ,inferInstance,inferInstance,Perm.sumCongr ρ π,?_,?_⟩
    · rw [Fintype.card_sum,eq,Nat.succ_mul]
      omega
    intro σ hb
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step σ hb) hz).trans (one_more cyc π (by omega) σ hb)

end Diameter250.Shuffle
