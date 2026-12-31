import OrderJoin.Packing
import Mathlib.NumberTheory.Chebyshev

/-!
# An elementary large-order lemma for dense sets of permutations

The order is exponential in t. For large N one may take t of order
sqrt N. A short lift of each letter suffices, with no injectivity
assumption on the homomorphism.
-/
open Finset Equiv ShortNormal
open scoped Classical
noncomputable section
namespace TwoReadings
variable {Ω : Type*} [Fintype Ω] {X : Finset (Perm Ω)}

def budget (t N : ℕ) := t*(t*(2*(2*N^3+8)))

structure Size (t N : ℕ) : Prop where
  nontrivial : 1 < N
  seven : 7 ≤ t
  small : 20*(t*(t+2)) < 7*N
  room : (2*(t+2))^3 ≤ N^2

local notation "N" => Fintype.card Ω

theorem order {t : ℕ} (s : Size t N) (big : N^(9*N) ≤ X.card^10) :
    ∃ g, Path (alphabet X) (budget t N) g ∧ 2^t ≤ orderOf g := by
  have manyParts : 7*N ≤ 10*(wide X).card := by
    let _ : LinearOrder Ω := LinearOrder.lift' _ (Fintype.equivFin Ω).injective
    exact many s.nontrivial X big
  have sp : Space X t := ⟨manyParts,s.small,s.room⟩
  obtain ⟨_,g,_,_,p,div⟩ := pack sp t le_rfl
  have lcm : Nat.lcmUpto t ∣ orderOf g := by
    apply Finset.lcm_dvd
    intro j hj
    exact div j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  exact ⟨g,p,(Chebyshev.two_pow_le_lcmUpto s.seven).trans (Nat.le_of_dvd (orderOf_pos g) lcm)⟩

section
variable {G : Type*} [Group G] (d : Ten.Law.Gauge G) (f : G →* Perm Ω)
    {R : ℝ} {m : ℕ} {g : Perm Ω}

omit [Fintype Ω] in
theorem lift (hr : 0 ≤ R) (each : ∀ x ∈ X, ∃ u, f u=x ∧ d.dist u ≤ R)
    (path : Path (alphabet X) m g) : ∃ v, f v=g ∧ d.dist v ≤ m*R := by
  have letter (x) (hx : x ∈ alphabet X) : ∃ u, f u=x ∧ d.dist u ≤ R := by
    rcases hx with hx|hx
    · exact each _ hx
    obtain ⟨u,e,b⟩ := each _ hx
    exact ⟨u⁻¹,by rw [map_inv,e,inv_inv],by rwa [d.rev]⟩
  obtain ⟨w,ok,len,rfl⟩ := path
  suffices h : ∃ v, f v=w.prod ∧ d.dist v ≤ (w.length:ℝ)*R by
    obtain ⟨v,e,b⟩ := h
    exact ⟨v,e,b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) hr)⟩
  clear len
  induction w with
  | nil =>
    exact ⟨1,by simp,by simp [d.unit]⟩
  | cons x w ih =>
    obtain ⟨u,e,b⟩ := letter x (ok x (by simp))
    obtain ⟨v,a,c⟩ := ih (fun y hy => ok y (List.mem_cons_of_mem x hy))
    refine ⟨u*v,by rw [List.prod_cons,map_mul,e,a],?_⟩
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (d.triangle _ _).trans (add_le_add b c)

theorem lift_order [Finite G] {t : ℕ} (s : Size t N) (big : N^(9*N) ≤ X.card^10)
    (hr : 0 ≤ R) (each : ∀ x ∈ X, ∃ u, f u=x ∧ d.dist u ≤ R) :
    ∃ u, d.dist u ≤ (budget t N:ℝ)*R ∧ 2^t ≤ orderOf u := by
  obtain ⟨g,p,l⟩ := order s big
  obtain ⟨u,rfl,c⟩ := lift d f hr each p
  exact ⟨u,c,l.trans (Nat.le_of_dvd (orderOf_pos u) (orderOf_map_dvd f u))⟩

#print axioms order
#print axioms lift_order
end
end TwoReadings
end
