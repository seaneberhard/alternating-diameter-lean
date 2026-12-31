import Vacancy.Seats
import Parameters.Complete

/-!
# One pin set controls all small vacancy graphs

The only numerical expense is polynomial in the size of the vacancy
graph, which is at most the cube of the logarithm.
-/
open Finset Equiv Real Filter JoinActions Ten.Law
open scoped Classical
noncomputable section
namespace Vacancy
variable {G Ω : Type*} [Group G] {f : G →* Perm Ω} {d : Gauge G}
    {P A : Finset Ω} {R T : ℝ} {n k : ℕ}

theorem price (a : ℕ) (aa : 1 ≤ a) (ka : k ≤ a) (hr : 0 ≤ R) :
    (k * bill a:ℕ)*(a*R) ≤ 20*(a:ℝ)^5*R := by
  have one : 1 ≤ (a:ℝ)^3 := one_le_pow₀ (by exact_mod_cast aa)
  have upper : (bill a:ℝ) ≤ 20*(a:ℝ)^3 := by
    unfold bill
    push_cast
    linarith only [one]
  push_cast
  calc
    _ ≤ (a:ℝ)*(20*(a:ℝ)^3)*(a*R) := by gcongr
    _ = _ := by ring

theorem at_cost (hr : 0 ≤ R)
    (many : 2*(k+2)*A.card < pairs (edge f d P A R) A)
    (top : 20*(A.card:ℝ)^5*R ≤ T) :
    ∃ Z ⊆ A, Z.card=k ∧ Full f d T P Z := by
  obtain ⟨Z,sub,eq,ok⟩ := dense hr many
  have le : k ≤ A.card := eq.ge.trans (card_le_card sub)
  have pos : 1 ≤ A.card := by
    by_contra! h
    have e : A=∅ := card_eq_zero.mp (by omega)
    simp [e,pairs] at many
  refine ⟨Z,sub,eq,?_⟩
  intro σ
  obtain ⟨g,c,p,b⟩ := ok σ
  exact ⟨g,c.trans ((price _ pos le hr).trans top),p,b⟩

def radius (n : ℕ) := (n:ℝ)^(0.043:ℝ)

theorem margins : ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, (a:ℝ) ≤ (log (n:ℝ))^3 →
    20*(a:ℝ)^5*radius n ≤ JoinScale.R n := by
  filter_upwards [Ten.Reload.polylog (by norm_num : (0:ℝ) < 0.007) 20 15,
    eventually_ge_atTop 1] with n low hn
  intro a cap
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold radius JoinScale.R
  calc
    _ ≤ 20*((log (n:ℝ))^3)^5 * (n:ℝ)^(0.043:ℝ) := by gcongr
    _ ≤ (n:ℝ)^(0.007:ℝ)*(n:ℝ)^(0.043:ℝ) := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_right low (by positivity)
    _ = _ := by rw [← rpow_add p]; norm_num

def Thin (f : G →* Perm Ω) (d : Gauge G) (P : Finset Ω) (n : ℕ) :=
  ∀ A : Finset Ω, Disjoint P A → (A.card:ℝ) ≤ (log (n:ℝ))^3 →
    pairs (edge f d P A (radius n)) A ≤ 2*(JoinScale.k (log (n:ℝ))+2)*A.card

universe u v
theorem sparse :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} {Ω : Type v} [Group G] [Finite G] [Fintype Ω]
      (f : G →* Perm Ω) (d : Gauge G), Fintype.card Ω ≤ n →
      (∀ x, d.dist x ≤ (n:ℝ)^(0.1:ℝ) → orderOf x ≤ n) →
      ∃ P : Finset Ω, (P.card:ℝ) ≤ 10008*(log (n:ℝ))^2 ∧ Thin f d P n := by
  filter_upwards [JoinScale.obstruction.{u,v},JoinScale.eventually_far,margins]
    with n obs far safe
  intro G Ω _ _ _ f d deg small
  obtain ⟨P,low,bad⟩ := obs f d deg small
  refine ⟨P,(Nat.cast_le.mpr low.le).trans far.points.2,?_⟩
  intro A sep size
  by_contra! dense
  obtain ⟨Z,sub,eq,full⟩ := at_cost (by unfold radius; positivity) dense (safe _ size)
  exact bad Z (Disjoint.mono_right sub sep) eq full

#print axioms sparse
end Vacancy
end
