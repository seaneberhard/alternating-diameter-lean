import Vacancy.Fill
import Actions.Grid

/-!
# Lifting through the action on the occupied positions

The vacancy may return to a different untracked position in the
larger action. We only track the occupied positions Q and the pins P.
-/
open Finset Equiv ShortNormal TwoReadings JoinActions Ten.Law
open scoped Classical
noncomputable section
namespace Vacancy
variable {G Ω : Type*} [Group G] {f : G →* Perm Ω} {d : Gauge G}
    {P Q : Finset Ω} {R T : ℝ} {x y : Perm Q}

def Carries (f : G →* Perm Ω) (d : Gauge G) (P : Finset Ω) (R : ℝ)
    {Q : Finset Ω} (x : Perm Q) :=
  ∃ g, d.dist g ≤ R ∧ Fixes f g P ∧ ∀ a : Q, f g a = (x a).val

def letters (f : G →* Perm Ω) (d : Gauge G) (P Q : Finset Ω) (R : ℝ) : Finset (Perm Q) :=
  univ.filter (Carries f d P R)

theorem letter_iff : x ∈ letters f d P Q R ↔ Carries f d P R x :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem Carries.id (f : G →* Perm Ω) (d : Gauge G) (P Q : Finset Ω) (hr : 0 ≤ R) :
    Carries f d P R (1 : Perm Q) :=
  ⟨1,d.unit.le.trans hr,Fixes.id _ _,by intro a; rw [map_one]; rfl⟩

theorem Carries.weaken (h : Carries f d P R x) (inc : R ≤ T) : Carries f d P T x := by
  obtain ⟨u,c,p,a⟩ := h
  exact ⟨u,c.trans inc,p,a⟩

theorem Carries.mul (h : Carries f d P R x) (k : Carries f d P T y) :
    Carries f d P (R+T) (x*y) := by
  obtain ⟨u,c,p,a⟩ := h
  obtain ⟨v,b,q,e⟩ := k
  exact ⟨u*v,(d.triangle _ _).trans (add_le_add c b),p.mul q,fun z => by
    rw [map_mul,Perm.mul_apply,e,a,Perm.mul_apply]⟩

theorem Carries.inv (h : Carries f d P R x) : Carries f d P R x⁻¹ := by
  obtain ⟨u,c,p,a⟩ := h
  refine ⟨u⁻¹,by rwa [d.rev],p.inv,fun z => ?_⟩
  rw [map_inv]
  change (f u).symm z.val = (x.symm z).val
  rw [Equiv.symm_apply_eq,a,Equiv.apply_symm_apply]

theorem carries_path {k : ℕ} (hr : 0 ≤ R) (h : Path (alphabet (letters f d P Q R)) k x) :
    Carries f d P (k*R) x := by
  obtain ⟨w,all,len,rfl⟩ := h
  suffices p : Carries f d P (w.length*R) w.prod from
    p.weaken (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) hr)
  clear len
  induction w with
  | nil => exact Carries.id _ _ _ _ (by positivity)
  | cons z w ih =>
    have a : Carries f d P R z := by
      rcases all z (by simp) with e|e
      · exact letter_iff.mp e
      simpa using (letter_iff.mp e).inv
    have b := ih (fun y hy => all y (List.mem_cons_of_mem _ hy))
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm,List.prod_cons]
    exact a.mul b

theorem select {k : ℕ} (space : k+2 ≤ Q.card) :
    ∃ Z ⊆ Q, Z.card=k ∧ ∃ r ∈ Q, ∃ s ∈ Q, r ≠ s ∧ r ∉ Z ∧ s ∉ Z := by
  obtain ⟨Z,hZ,eq⟩ := le_card_iff_exists_subset_card.mp (show k ≤ Q.card by omega)
  have two : 1 < (Q \ Z).card := by rw [card_sdiff_of_subset hZ]; omega
  obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp two
  exact ⟨Z,hZ,eq,r,(mem_sdiff.mp hr).1,s,(mem_sdiff.mp hs).1,rs,
    (mem_sdiff.mp hr).2,(mem_sdiff.mp hs).2⟩

theorem realise {k : ℕ} (hr : 0 ≤ R) (space : k+2 ≤ Q.card)
    (connected : ∀ a b, Link (letters f d P Q R) a b) :
    ∃ Z ⊆ Q, Z.card=k ∧ Full f d ((k*bill Q.card:ℕ)*R) P Z := by
  obtain ⟨Z,sub,eq,r,hrq,s,hsq,rs,rr,ss⟩ := select space
  let e : Z ↪ Q := ⟨fun z => ⟨z.val,sub z.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun t : Q => t.val) h)⟩
  have outR (z : Z) : e z ≠ (⟨r,hrq⟩ : Q) := fun h => by
    have a : z.val=r := congrArg (fun t : Q => t.val) h
    exact rr (a ▸ z.property)
  have outS (z : Z) : e z ≠ (⟨s,hsq⟩ : Q) := fun h => by
    have a : z.val=s := congrArg (fun t : Q => t.val) h
    exact ss (a ▸ z.property)
  have ne : (⟨r,hrq⟩ : Q) ≠ ⟨s,hsq⟩ := fun h => rs (congrArg Subtype.val h)
  refine ⟨Z,sub,eq,?_⟩
  intro σ
  obtain ⟨u,p,a⟩ := fill connected e ne outR outS k σ
    ((card_le_univ _).trans_eq (by rw [Fintype.card_coe,eq]))
  obtain ⟨g,c,fix,ok⟩ := carries_path hr p
  rw [Fintype.card_coe] at c
  exact ⟨g,c,fix,fun z => (ok (e z)).trans (congrArg Subtype.val (a z))⟩

#print axioms realise
end Vacancy
end
