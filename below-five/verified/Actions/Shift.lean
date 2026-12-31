import Actions.Zones

/-!
# The shift by one batch

The commutator fixes P pointwise because s does and v preserves P.
On the previous batch its values recover the record of v on the
current batch. The lift s is unrestricted off the prescribed sets.
-/
open Finset Equiv Ten.Law
open scoped Classical
noncomputable section
namespace JoinActions
variable {G Ω : Type*} [Group G] {f : G →* Perm Ω} {d : Gauge G}
    {P A B C : Finset Ω} {R : ℝ} {s v : G}

def jump (s v : G) := s⁻¹*v*s*v⁻¹

theorem jump_cost (hs : d.dist s ≤ R) (hv : d.dist v ≤ 4*R) :
    d.dist (jump s v) ≤ 10*R := by
  unfold jump
  linarith only [d.triangle (s⁻¹*v*s) v⁻¹,d.triangle (s⁻¹*v) s,
    d.triangle s⁻¹ v,d.rev v,d.rev s,hs,hv]

theorem jump_fixed (hs : Fixes f s P) (hv : Keeps f v P) : Fixes f (jump s v) P := by
  intro z hz
  have e := hs _ ((hv.inv z).mpr hz)
  rw [map_inv] at e
  simp only [jump,map_mul,map_inv,Perm.mul_apply,e]
  change (f s).symm (f v ((f v).symm z)) = z
  rw [Equiv.apply_symm_apply,Equiv.symm_apply_eq]
  exact (hs z hz).symm

theorem jump_in (hs : s ∈ H f d R P A) (hv : v ∈ J f d (4*R) P (A ∪ B)) :
    jump s v ∈ H f d (10*R) P A :=
  ⟨jump_cost hs.1 hv.1,jump_fixed hs.2.1 hv.2.1,
    jump_fixed hs.2.2 (hv.2.2.sub subset_union_left).keeps⟩

theorem jump_value (hv : v ∈ J f d (4*R) P (A ∪ B)) (s : G) (z : Ω) (hz : z ∈ B) :
    f (jump s v) z = (f s)⁻¹ (f v (f s z)) := by
  have e := hv.2.2.inv z (mem_union_right A hz)
  rw [map_inv] at e
  simp only [jump,map_mul,map_inv,Perm.mul_apply,e]

variable [Fintype Ω]
open Record

theorem shift (hs : s ∈ H f d R P A) (cover : ∀ z ∈ C, ∃ a ∈ B, f s a = z) :
    count f (J f d (4*R) P (A ∪ B)) C ≤ count f (H f d (10*R) P A) B := by
  let D := Record f (J f d (4*R) P (A ∪ B)) C
  let F : D → Record f (H f d (10*R) P A) B :=
    fun t => write f B (jump_in hs (belongs t))
  have inj : Function.Injective F := by
    intro u v e
    apply unique
    intro z hz
    obtain ⟨a,ha,rfl⟩ := cover _ hz
    have h := recover (hx:=jump_in hs (belongs u)) (hy:=jump_in hs (belongs v)) e a ha
    rw [jump_value (belongs u) _ _ ha,jump_value (belongs v) _ _ ha] at h
    exact ((f s)⁻¹).injective h
  simpa only [D,Record,count,Fintype.card_coe] using Fintype.card_le_of_injective F inj

#print axioms shift
end JoinActions
end
