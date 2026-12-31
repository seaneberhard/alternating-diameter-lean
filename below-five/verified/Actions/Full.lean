import Actions.Combine
import Actions.Grid

/-!
# Joining full actions

It is enough to realise every permutation of the next k-set while
pinning the previous union. Two more available points would allow the
same hypothesis to be supplied by an alternating action.
-/
open Finset Equiv Real Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] [Fintype Ω]
    {f : G →* Perm Ω} {d : Gauge G} {P Z : Finset Ω}
    {n b r w D m k t : ℕ} {R A : ℝ}

omit [Fintype Ω] in
theorem preserves {g : G} {σ : Perm Z} (e : ∀ z : Z, f g z = (σ z).val) : Keeps f g Z := by
  intro z
  constructor
  · intro hz
    obtain ⟨a,q⟩ := σ.surjective ⟨f g z,hz⟩
    have same : f g a = f g z := (e a).trans (congrArg Subtype.val q)
    exact (f g).injective same ▸ a.property
  · intro hz
    rw [show f g z = (σ ⟨z,hz⟩).val from e ⟨z,hz⟩]
    exact (σ _).property

theorem factorial (full : Full f d R P Z) :
    Z.card.factorial ≤ count f (supply f d R P Z) Z := by
  choose g len pin act using full
  have ok (σ) : g σ ∈ supply f d R P Z := ⟨len σ,pin σ,preserves (act σ)⟩
  let F : Perm Z → Record f (supply f d R P Z) Z := fun σ => Record.write f Z (ok σ)
  have inj : Function.Injective F := by
    intro u v h
    apply Equiv.ext
    intro z
    exact Subtype.ext (((act u z).symm.trans
      (Record.recover (hx:=ok u) (hy:=ok v) h _ z.property)).trans (act v z))
  simpa only [Record,count,Fintype.card_perm,Fintype.card_coe] using Fintype.card_le_of_injective F inj

theorem block (full : Full f d R P Z) (size : Z.card = r*w*b)
    (quant : A ≤ log (Z.card.factorial:ℝ)) : Block f d R P Z b r w A := by
  let e : Fin (r*w) × Fin b ≃ Z := Fintype.equivOfCardEq
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,size])
  exact ⟨⟨row e,all_rows e,row_card e,exchanges e full⟩,quant.trans
    (log_le_log (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast factorial full))⟩

theorem join_full [Finite G] (hn : Fintype.card Ω ≤ n)
    (p : Parameters n k m b r w D t R A) (eq : k=r*w*b)
    (quant : A ≤ log (k.factorial:ℝ))
    (offer : ∀ P : Finset Ω, P.card < m*k → ∃ Z, Disjoint P Z ∧ Z.card=k ∧ Full f d R P Z) :
    ∃ x, d.dist x ≤ (TwoReadings.budget t (m*k):ℝ)*radius w R D ∧ 2^t ≤ orderOf x := by
  apply join hn p
  intro P h
  obtain ⟨Z,sep,size,all⟩ := offer P h
  exact ⟨Z,sep,size,block all (size.trans eq) (by rwa [size])⟩

#print axioms block
#print axioms join_full
end JoinActions
end
