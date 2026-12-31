import CoprimeOrbit.Quotient

/-!
# Class two subgroups of coprime order are small
-/
open Subgroup Finset MulAction SparseAction
open scoped Classical
noncomputable section
namespace CoprimeOrbit
variable {G B : Type*} [Group G] [CommGroup B] {f : G →* MulAut B}
    {W Y T : Subgroup B} {U J H : Subgroup G} {x y z : B} {a b : G} {n k q : ℕ}
variable {m : ℕ} {ι : Type*} {X : Fin n → Subgroup B}

theorem Profile.limit [Finite B] (s : Profile f X m) (room : Avoid n k m) (hk : 0 < k)
    (small : Nat.card B ≤ 2^(n^2)) (h : FaithfulOn f U)
    (cp : Nat.Coprime (Nat.card U) (Nat.card B))
    (z : ⁅U,U⁆ ≤ centralizer (U:Set G)) :
    Nat.card U ≤ n^(6*k) := by
  obtain ⟨P,hit⟩ := s.observe room small h cp z
  have : Nonempty (Fin k ⊕ Fin k) := ⟨.inl ⟨0,hk⟩⟩
  let _ := onSubgroups f
  rw [←record U (packet X P)]
  refine (Nat.mul_le_mul (s.packet_orbit P U) (bound_pin U _ cp z hit)).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (s.packet_cost P) 2)).trans_eq ?_
  rw [Nat.card_sum,Nat.card_fin,←pow_mul,←pow_add]
  congr 1
  omega

#print axioms Profile.limit
end CoprimeOrbit
end
