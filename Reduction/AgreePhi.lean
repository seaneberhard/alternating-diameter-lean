import Reduction.AgreeBase

/-! The agreement quantity of §11 takes the maximum over the whole symmetric
group. The record argument only needs centres in the given ball. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Agreement
open Classical
variable {n : ℕ} {S : Finset (A n)} {r a : ℝ}

def family (S : Finset (A n)) (r a : ℝ) (σ : Equiv.Perm (Fin n)) : Finset (A n) :=
  (ball S r).filter fun Y =>
    ⌈(n:ℝ)^(1-a)⌉₊ ≤ (univ.filter fun i : Fin n => Y.val i = σ i).card

def Phi (S : Finset (A n)) (r a : ℝ) : ℝ :=
  log ((univ.sup fun σ : Equiv.Perm (Fin n) => (family S r a σ).card : ℕ) : ℝ)

theorem cap_of_phi (hn : 1 ≤ n) (ha : 0 < a) (phi : Phi S r a ≤ volume S r / 2) :
    Cap (ball S r) ((n:ℝ)^(1-a)) (exp (volume S r / 2)) := by
  intro Z hZ
  have sub : (ball S r).filter (fun Y => close ((n:ℝ)^(1-a)) Y Z) ⊆ family S r a Z.val := by
    intro Y hY
    obtain ⟨mem,c⟩ := mem_filter.mp hY
    exact mem_filter.mpr ⟨mem,Nat.ceil_le.mpr c⟩
  have bound := Finset.le_sup (f:=fun σ : Equiv.Perm (Fin n) => (family S r a σ).card)
    (mem_univ Z.val)
  have z : Z ∈ family S r a Z.val := by
    refine mem_filter.mpr ⟨hZ,Nat.ceil_le.mpr ?_⟩
    simp only [filter_true,card_univ,Fintype.card_fin]
    exact (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (show 1-a ≤ 1 by linarith)).trans_eq
      (rpow_one _)
  have pos := Nat.cast_pos (α:=ℝ) |>.mpr ((Finset.card_pos.mpr ⟨Z,z⟩).trans_le bound)
  exact (Nat.cast_le.mpr ((card_le_card sub).trans bound)).trans ((log_le_iff_le_exp pos).mp phi)

end Babai.Alt.Agreement
end
