import CoprimeOrbit.Profiles

/-!
# The orbit and index of an intersection

Both are charged by the same number of letters.
-/
open Subgroup Finset MulAction SparseAction
open scoped Classical
noncomputable section
namespace CoprimeOrbit
variable {G B : Type*} [Group G] [CommGroup B] {f : G →* MulAut B}
    {W Y T : Subgroup B} {U J H : Subgroup G} {x y z : B} {a b : G} {n k q : ℕ}
variable {m : ℕ} {ι : Type*} {X : Fin n → Subgroup B}


@[instance_reducible] def onSubgroups (f : G →* MulAut B) :
    MulAction G (Subgroup B) where
  smul g Y := Y.map (f g).toMonoidHom
  one_smul Y := by
    change Y.map (f 1).toMonoidHom = Y
    rw [map_one]
    exact Subgroup.map_id _
  mul_smul u v Y := by
    change Y.map (f (u*v)).toMonoidHom = (Y.map (f v).toMonoidHom).map (f u).toMonoidHom
    rw [map_mul,Subgroup.map_map]
    rfl

theorem Profile.packet_cost [Fintype ι] [Finite B] (s : Profile f X m) (P : ι → Fin n) :
    Nat.card (B ⧸ packet X P) ≤ n^(Nat.card ι) := by
  let chi : B →* ((i : ι) → B ⧸ X (P i)) :=
    { toFun := fun x i => QuotientGroup.mk' (X (P i)) x
      map_one' := by ext i; simp
      map_mul' := by intro a b; ext i; simp }
  have ker : chi.ker = packet X P := by
    ext x
    rw [MonoidHom.mem_ker,mem_packet,funext_iff]
    exact forall_congr' fun i => QuotientGroup.eq_one_iff _
  rw [←ker,←Subgroup.index_eq_card,Subgroup.index_ker]
  refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
  rw [Nat.card_pi,Nat.card_eq_fintype_card (α:=ι)]
  conv_rhs => rw [←Finset.card_univ,←Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => s.small (P i))

theorem Profile.packet_orbit [Nonempty ι] [Finite ι] (s : Profile f X m)
    (P : ι → Fin n) (U : Subgroup G) :
    let _ := onSubgroups f
    Nat.card (orbit U (packet X P)) ≤ n^(Nat.card ι) := by
  let _ := onSubgroups f
  have reach (Y : orbit U (packet X P)) : ∃ Q : ι → Fin n, packet X Q = Y.val := by
    obtain ⟨Y,⟨u,rfl⟩⟩ := Y
    choose v hv using s.moves u.val
    refine ⟨v ∘ P,?_⟩
    change _ = (packet X P).map (f u.val).toMonoidHom
    rw [packet,packet,Subgroup.map_iInf _ (f u.val).injective]
    exact iInf_congr (fun i => (hv _).symm)
  choose Q hQ using reach
  have inj : Function.Injective Q := by
    intro a b e
    apply Subtype.ext
    rw [←hQ a,←hQ b,e]
  have b := Nat.card_le_card_of_injective Q inj
  rwa [Nat.card_fun,Nat.card_fin] at b

#print axioms Profile.packet_cost
#print axioms Profile.packet_orbit
end CoprimeOrbit
end
