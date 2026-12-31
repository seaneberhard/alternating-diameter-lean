import Families.Probe
import Mathlib.Data.Fintype.BigOperators

/-!
# Compressing a family by recording commutators or conjugates

When two words have identical records their quotient commutes
with the entire test family. Thus at most n words can have the
same record, no matter which family is chosen.
-/
open Real Finset Filter Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law Ten.Passage.Reduce
open scoped Classical
noncomputable section
namespace Families
variable {n m q : ℕ} {H K J : Subgroup (A n)} {X : Finset (Fin n)}
    {U V W T : Finset (A n)} {a b u v : A n} {d : Gauge (A n)} {B R L : ℝ}
local notation "O" => Ten.LocalBreak.orbit

theorem differences (h : Cheap H d L V) (margin : 2*L ≤ R) (a : v ∈ V) (b : u ∈ V) :
    v*u⁻¹ ∈ H ∧ d.dist (v*u⁻¹) ≤ R := by
  refine ⟨H.mul_mem (h.1 _ a) (H.inv_mem (h.1 _ b)),(d.triangle _ _).trans ?_⟩
  rw [d.rev]
  linarith only [h.2 _ a,h.2 _ b,margin]

theorem one_code {α : Type*} [DecidableEq α] (code : A n → α)
    (h : Exclusion H d R) (large : n < U.card) (u : Cheap H d R U)
    (v : Cheap H d L V) (margin : 2*L ≤ R)
    (comm : ∀ a ∈ V, ∀ b ∈ V, code a = code b → ∀ x ∈ U, x*(a*b⁻¹)=a*b⁻¹*x)
    (z : α) : (V.filter fun a => code a = z).card ≤ n := by
  let Z := V.filter fun a => code a = z
  by_contra! big
  obtain ⟨b,hb⟩ := card_pos.mp ((Nat.zero_le n).trans_lt big)
  obtain ⟨vb,eb⟩ := mem_filter.mp hb
  let Y := Z.image (· * b⁻¹)
  have many : n < Y.card := by
    unfold Y
    rw [card_image_of_injective _ (mul_left_injective b⁻¹)]
    exact big
  have cert (y : A n) (hy : y ∈ Y) :
      y ∈ H ∧ d.dist y ≤ R ∧ ∀ x ∈ U, x*y=y*x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨va,ea⟩ := mem_filter.mp ha
    have t := differences v margin va vb
    exact ⟨t.1,t.2,comm _ va _ vb (ea.trans eb.symm)⟩
  exact h U Y u ⟨fun _ e => (cert _ e).1,fun _ e => (cert _ e).2.1⟩ large many
    (fun x hx y hy => (cert y hy).2.2 x hx)

theorem compress (safe : Safe d R) (h : Exclusion H d R)
    (large : n < U.card) (u : Cheap H d R U) (v : Cheap H d L V) (margin : 2*L ≤ R)
    (read : A n → A n → A n)
    (ok : ∀ x a b, read x a = read x b → x*(a*b⁻¹)=a*b⁻¹*x)
    (range : ∀ x ∈ U, ∀ y ∈ V, read x y ∈ W) :
    V.card ≤ n*W.card^reach n := by
  obtain ⟨f,hf,check⟩ := probes safe (card_pos.mp ((Nat.zero_le n).trans_lt large)) u.2
  let code (a : A n) (i : Fin (reach n)) := read (f i.val) a
  let S := Fintype.piFinset (fun _ : Fin (reach n) => W)
  have reads : ∀ a ∈ V, code a ∈ S := fun a ha => Fintype.mem_piFinset.mpr
    (fun i => range _ (hf _) _ ha)
  have good : ∀ a ∈ V, ∀ b ∈ V, code a = code b → ∀ x ∈ U, x*(a*b⁻¹)=a*b⁻¹*x := by
    intro a ha b hb eq
    exact check _ (differences v margin ha hb).2 (fun i hi =>
      ok _ a b (congrFun eq ⟨i,hi⟩))
  have p := card_le_mul_card_image_of_maps_to reads n
    (fun z _ => one_code code h large u v margin good z)
  simpa only [S,Fintype.card_piFinset_const] using p

#print axioms compress
end Families
end
