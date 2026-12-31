import CoprimeOrbit.ClassTwo
import Maximal.Action

/-!
# The letter stabilizers as a system of subgroups

Only three properties will be needed. Each stabilizer has small
index, the family is invariant under conjugation, and no nonidentity
element belongs to many stabilizers.
-/
open Subgroup Finset MulAction SparseAction
open scoped Classical
noncomputable section
namespace CoprimeOrbit
variable {G B : Type*} [Group G] [CommGroup B] {f : G →* MulAut B}
    {W Y T : Subgroup B} {U J H : Subgroup G} {x y z : B} {a b : G} {n k q : ℕ}
variable {m : ℕ} {ι : Type*} {X : Fin n → Subgroup B}

def marks (X : Fin n → Subgroup B) (x : B) : Finset (Fin n) :=
  univ.filter fun i => x ∈ X i

structure Profile (f : G →* MulAut B) (X : Fin n → Subgroup B) (m : ℕ) : Prop where
  small : ∀ i, Nat.card (B ⧸ X i) ≤ n
  moves : ∀ g : G, ∀ i, ∃ j, (X i).map (f g).toMonoidHom = X j
  few : ∀ x, x ≠ 1 → (marks X x).card ≤ m

def packet (X : Fin n → Subgroup B) (P : ι → Fin n) := ⨅ i, X (P i)

theorem mem_packet {P : ι → Fin n} : x ∈ packet X P ↔ ∀ i, x ∈ X (P i) := by
  rw [packet,mem_iInf]

def Avoid (n k m : ℕ) := n^2*m^k < n^k

def forbidden (X : Fin n → Subgroup B) (x : B) (k : ℕ) :=
  Fintype.piFinset (fun _ : Fin k => marks X x)

theorem Profile.avoid (s : Profile f X m) (room : Avoid n k m)
    {Z : Finset B} (few : Z.card ≤ n^2) (ne : ∀ z ∈ Z, z ≠ 1) :
    ∃ P : Fin k → Fin n, ∀ z ∈ Z, z ∉ packet X P := by
  let bad := Z.biUnion (fun z => forbidden X z k)
  have size : bad.card ≤ n^2*m^k := by
    apply card_biUnion_le.trans
    apply le_trans (b:=∑ _ ∈ Z, m^k)
    · apply sum_le_sum
      intro z hz
      rw [forbidden,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
      exact Nat.pow_le_pow_left (s.few z (ne z hz)) k
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ few
  by_contra! no
  have cover : univ ⊆ bad := by
    intro P _
    obtain ⟨z,hz,b⟩ := no P
    exact mem_biUnion.mpr ⟨z,hz,Fintype.mem_piFinset.mpr
      (fun i => mem_filter.mpr ⟨mem_univ _,mem_packet.mp b i⟩)⟩
  have all := (card_le_card cover).trans size
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at all
  exact (lt_irrefl _ (all.trans_lt room))

#print axioms Profile.avoid
end CoprimeOrbit
end
