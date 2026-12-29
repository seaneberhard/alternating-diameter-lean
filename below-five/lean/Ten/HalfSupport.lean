import Ten.HalfLaw

/-!
# Support of the two independent halves

The radius may be word length or displacement of one fixed vector.
Subadditivity and invariance under inversion suffice.
-/

open Finset Equiv
open scoped Classical
noncomputable section
namespace Ten.Law
open Ten.Involution

structure Gauge (G : Type*) [Group G] where
  dist : G → ℝ
  unit : dist 1 = 0
  rev : ∀ g, dist g⁻¹ = dist g
  triangle : ∀ u v, dist (u*v) ≤ dist u + dist v

section
variable {G : Type*} [Group G] [Fintype G] (p q : Law G) (d : Gauge G)
    {R S : ℝ}

def inside (R : ℝ) := ∀ u, p.w u ≠ 0 → d.dist u ≤ R

theorem inside_prod (hp : p.inside d R) (hq : q.inside d S) :
    (p.prod q).inside d (R+S) := by
  intro u hu
  have e : ∃ v, p.w v * q.w (v⁻¹*u) ≠ 0 := by
    by_contra! h
    apply hu
    exact sum_eq_zero (fun v _ => h v)
  obtain ⟨v,h⟩ := e
  have g := (d.triangle v (v⁻¹*u)).trans (add_le_add
    (hp v (left_ne_zero_of_mul h)) (hq _ (right_ne_zero_of_mul h)))
  rwa [mul_inv_cancel_left] at g

theorem inside_rev (hp : p.inside d R) : p.rev.inside d R := by
  intro u hu
  rw [← d.rev]
  exact hp _ hu

theorem inside_power (hp : p.inside d R) (k : ℕ) : (p.power k).inside d (k*R) := by
  induction k with
  | zero =>
    rw [power,Nat.cast_zero,zero_mul]
    intro u hu
    by_cases e : u = 1
    · rw [e,d.unit]
    · exact (hu (by simp [unitLaw,e])).elim
  | succ k ih =>
    rw [power,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact inside_prod _ _ _ hp ih

theorem inside_half (hp : p.inside d R) (m : ℕ) : (p.halfLaw m).inside d (m*R) := by
  have h := inside_prod _ _ _ (inside_rev p d hp) hp
  obtain ⟨k,hk⟩ : ∃ k, m = k+k ∨ m = k+k+1 := ⟨m/2,by omega⟩
  rcases hk with rfl|rfl
  · rw [half_even,Nat.cast_add,add_mul,← mul_add]
    exact inside_power _ _ h _
  · rw [half_odd,Nat.cast_add,Nat.cast_one,Nat.cast_add,add_mul,one_mul,add_comm,
      add_mul,← mul_add]
    exact inside_prod _ _ _ hp (inside_power _ _ h _)

end

theorem half_test {n : ℕ} {H : Subgroup (Perm (Fin n))} (p : Law H) (d : Gauge H)
    {R B : ℝ} (hp : p.inside d R) {T m : ℕ} (hm : m ≤ T) (hr : 0 ≤ R)
    (test : ∀ u, d.dist u ≤ 2*T*R → u^2 ≠ 1 → (fixedCount (Fin n) u:ℝ) ≤ B) :
    noHit H (p.halfLaw m).w B := by
  intro u v hu hv h
  apply test _ _ h
  have b := p.inside_half d hp m
  refine (d.triangle _ _).trans ?_
  rw [d.rev]
  calc
    _ ≤ m*R + m*R := add_le_add (b _ hu) (b _ hv)
    _ = 2*m*R := by ring
    _ ≤ _ := by gcongr

end Ten.Law

#print axioms Ten.Law.half_test
