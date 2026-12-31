import Vacancy.Paths
import Vacancy.Lift

/-!
# Closing a vacancy walk

Write the word from the first edge to the last, acting on the left.
After q steps it has the prescribed effect on the first q positions
and fixes all later positions except the current vacancy. Closing the
walk returns the vacancy to the initial point.
-/
open Finset Equiv JoinActions Ten.Law
open scoped Classical
noncomputable section
namespace Vacancy
variable {G Ω : Type*} [Group G] {f : G →* Perm Ω} {d : Gauge G}
    {P A : Finset Ω} {R : ℝ} {x : ℕ → Ω} {j q : ℕ}

def edge (f : G →* Perm Ω) (d : Gauge G) (P A : Finset Ω) (R : ℝ) (x y : Ω) :=
  x ≠ y ∧ ∃ g, d.dist g ≤ R ∧ Fixes f g P ∧ f g x=y ∧
    ∀ z ∈ A, z ≠ x → z ≠ y → f g z=z

theorem reverse (s t : Ω) (h : edge f d P A R s t) : edge f d P A R t s := by
  obtain ⟨ne,g,c,p,a,r⟩ := h
  refine ⟨ne.symm,g⁻¹,by rwa [d.rev],p.inv,?_,?_⟩
  · rw [map_inv,← a]
    exact (f g).symm_apply_apply _
  · intro z hz zt zs
    rw [map_inv]
    change (f g).symm z = z
    rw [Equiv.symm_apply_eq]
    exact (r _ hz zs zt).symm

theorem Line.ne {E : Ω → Ω → Prop} (l : Line A E x j) {a b : ℕ}
    (ha : a ≤ j) (hb : b ≤ j) (ab : a ≠ b) : x a ≠ x b :=
  fun e => ab (l.inj _ ha _ hb e)

theorem walk (l : Line A (edge f d P A R) x j) (le : q ≤ j) :
    ∃ g, d.dist g ≤ q*R ∧ Fixes f g P ∧
      (∀ a < q, f g (x a) = x (a+1)) ∧ ∀ a, q < a → a ≤ j → f g (x a) = x a := by
  induction q with
  | zero =>
    exact ⟨1,by simp [d.unit],Fixes.id _ _,by intros; omega,by intros; rw [map_one]; rfl⟩
  | succ q ih =>
    obtain ⟨g,c,p,b,u⟩ := ih (by omega)
    obtain ⟨_,s,t,k,a,e⟩ := l.step q le
    refine ⟨g*s,?_,p.mul k,?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul]
      exact (d.triangle _ _).trans (add_le_add c t)
    · intro i hi
      rw [map_mul,Perm.mul_apply]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
      · rw [a,u _ (by omega) le]
      rw [e _ (l.hit i (by omega)) (l.ne (by omega) (by omega) (by omega))
        (l.ne (by omega) (by omega) (by omega)),b i lt]
    · intro i hi top
      rw [map_mul,Perm.mul_apply,e _ (l.hit i top) (l.ne top (by omega) (by omega))
        (l.ne top (by omega) (by omega)),u i (by omega) top]

def Turn (f : G →* Perm Ω) (x : ℕ → Ω) (j q : ℕ) (g : G) :=
  (∀ a, 1 ≤ a → a < q → f g (x a) = x (a+1)) ∧
  f g (x q) = x 1 ∧ ∀ a, q < a → a ≤ j → f g (x a) = x a

theorem close (l : Line A (edge f d P A R) x j) (pos : 0 < q) (le : q ≤ j)
    (chord : edge f d P A R (x q) (x 0)) :
    ∃ g, d.dist g ≤ ((q:ℝ)+1)*R ∧ Fixes f g P ∧ Turn f x j q g := by
  obtain ⟨g,c,p,b,u⟩ := walk l le
  obtain ⟨_,s,t,k,a,e⟩ := chord
  refine ⟨g*s,?_,p.mul k,?_,?_,?_⟩
  · rw [add_mul,one_mul]
    exact (d.triangle _ _).trans (add_le_add c t)
  · intro i h hi
    rw [map_mul,Perm.mul_apply,e _ (l.hit i (by omega)) (l.ne (by omega) le (by omega))
      (l.ne (by omega) (by omega) (by omega)),b i hi]
  · rw [map_mul,Perm.mul_apply,a,b 0 pos]
  · intro i hi top
    rw [map_mul,Perm.mul_apply,e _ (l.hit i top) (l.ne top le (by omega))
      (l.ne top (by omega) (by omega)),u i hi top]

#print axioms close
end Vacancy
end
