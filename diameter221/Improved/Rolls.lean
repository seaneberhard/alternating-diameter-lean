import Improved.Swap
import Improved.Subgroup

/-!
# A free block and independently rotated blocks

The shuffle group is a product of Sym(h) and b cyclic groups of order m.
Translations by one already suffice. We do not need a lower bound on the
proportion of generators in a cyclic group.
-/
noncomputable section
open Equiv Equiv.Perm GroupDiameter Finset
open Real (rpow_le_rpow_of_exponent_le rpow_pos_of_pos log exp)
namespace Diameter250.Shuffle
variable {α β γ ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype ι] [DecidableEq ι]
variable {n t j h s m b ℓ : ℕ} {ν : Law (Perm (Fin n))}

omit [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι] in
lemma Contains.trans {χ : Perm ι} {π : Perm α} {τ : Perm β}
    (h : Contains χ π) (h' : Contains π τ) : Contains χ τ := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  exact ⟨f.trans e,fun x => (he (f x)).trans (congrArg e (hf x))⟩

abbrev Dial (m : ℕ) := Multiplicative (ZMod m)
abbrev Turns (b m : ℕ) := Fin b → Dial m
abbrev Index (h b m : ℕ) := Fin h ⊕ (Fin b × ZMod m)
abbrev Team (h b m : ℕ) := Perm (Fin h) × Turns b m

variable [NeZero m]

def tick (m : ℕ) [NeZero m] : Dial m := Multiplicative.ofAdd (1 : ZMod m)

def active (τ : Turns b m) := univ.filter fun i => τ i = tick m

def cycle (m : ℕ) [NeZero m] := Equiv.addLeft (1 : ZMod m)

lemma full (m : ℕ) [NeZero m] : Transitive (cycle m) := by
  intro a b
  have step (i : ℕ) : (cycle m ^ i) a = (i:ZMod m)+a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',Perm.mul_apply,ih]
      change 1 + ((i:ZMod m) + a) = _
      push_cast
      abel
  refine ⟨((b-a).val:ℤ),?_⟩
  rw [zpow_natCast,step,ZMod.natCast_zmod_val,sub_add_cancel]

def rolls (b m : ℕ) [NeZero m] : Turns b m →* Perm (Fin b × ZMod m) where
  toFun τ :=
    { toFun p := (p.1,(τ p.1).toAdd + p.2)
      invFun p := (p.1,p.2 - (τ p.1).toAdd)
      left_inv p := by simp
      right_inv p := by simp }
  map_one' := by ext p <;> simp
  map_mul' τ υ := by ext p <;> simp [add_assoc]

def act (h b m : ℕ) [NeZero m] : Team h b m →* Perm (Index h b m) :=
  (Perm.sumCongrHom _ _).comp ((MonoidHom.id _).prodMap (rolls b m))

lemma has_free (π : Perm (Fin h)) (τ : Turns b m) : Contains (act h b m (π,τ)) π :=
  ⟨Function.Embedding.inl,fun _ => rfl⟩

lemma has_copies (π : Perm (Fin h)) (τ : Turns b m) (enough : s ≤ #(active τ)) :
    Contains (act h b m (π,τ)) (copies s (cycle m)) := by
  obtain ⟨e⟩ : Nonempty (Fin s ↪ ↥(active τ)) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  let f := e.trans (Function.Embedding.subtype _)
  let g := (f.prodMap (Function.Embedding.refl (ZMod m))).trans
    (Function.Embedding.inr (α:=Fin h))
  refine ⟨g,?_⟩
  rintro ⟨i,a⟩
  have v : τ (f i) = tick m := (mem_filter.mp (e i).property).2
  change Sum.inr (α:=Fin h) (f i,(τ (f i)).toAdd + a) =
    Sum.inr (f i, (1:ZMod m)+a)
  rw [v]
  rfl

def numbering (h b m : ℕ) [NeZero m] : Index h b m ≃ Fin (h+b*m) :=
  Fintype.equivFinOfCardEq (by simp [Index,ZMod.card])

def shuffle (h b m : ℕ) [NeZero m] : Team h b m →* Perm (Fin (h+b*m)) :=
  (numbering h b m).permCongrHom.toMonoidHom.comp (act h b m)

lemma placed (e : Fin (h+b*m) ↪ Fin ℓ) (g : Team h b m) :
    Contains (viaEmbeddingHom e (shuffle h b m g)) (act h b m g) := by
  refine ⟨(numbering h b m).toEmbedding.trans e,fun i => ?_⟩
  simp [shuffle]

lemma has_fixed (e : Fin h ↪ Fin ℓ) (π : Perm (Fin h)) (spare : j+h ≤ ℓ) :
    Contains (viaEmbeddingHom e π) (copies j (cycle 1)) := by
  classical
  obtain ⟨f⟩ : Nonempty ((Fin j × ZMod 1) ↪ ↥(univ.map e)ᶜ) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,card_compl]
    simp
    omega
  refine ⟨f.trans (.subtype _),fun p => ?_⟩
  have hp : copies j (cycle 1) p = p := Prod.ext rfl (Subsingleton.elim _ _)
  rw [hp]
  exact viaEmbeddingHom_of_ne π (fun a ha => mem_compl.mp (f p).property
    (mem_map.mpr ⟨a,mem_univ _,ha⟩))

end Diameter250.Shuffle
