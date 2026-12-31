import Vacancy.Refine

/-!
# The refinement theorem with the chosen width

The shrinkage factor r may be any fixed natural number. The threshold
for n is allowed to depend on r. It is uniform in the group, the
action, the gauge and all subsequent pins.
-/
open Finset Equiv Real Filter Ten.Law
open scoped Classical
noncomputable section
namespace Vacancy

def width (n : ℕ) := ⌈(log (n:ℝ))^(1.9954:ℝ)⌉₊

theorem log_large {x : ℝ} (pos : 0 < x) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c ≤ (log (n:ℝ))^x :=
  ((tendsto_rpow_atTop pos).comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop c)

theorem log_shift {x y : ℝ} (lt : x < y) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c*(log (n:ℝ))^x ≤ (log (n:ℝ))^y := by
  filter_upwards [log_large (sub_pos.mpr lt) c,JoinScale.eventually_far] with n h far
  refine (mul_le_mul_of_nonneg_right h (rpow_nonneg far.pos.le x)).trans_eq ?_
  rw [← rpow_add far.pos,sub_add_cancel]

theorem widths (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, (width n:ℝ)+2 ≤ (log (n:ℝ))^3 ∧
      4*r^2*(JoinScale.k (log (n:ℝ))+2) ≤ width n+1 := by
  filter_upwards [JoinScale.eventually_far,
    log_shift (by norm_num : (1.9954:ℝ) < 3) 4,
    log_shift (by norm_num : (1.994:ℝ) < 1.9954) (40*(r:ℝ)^2)] with n s a b
  let L := log (n:ℝ)
  have round := s.round (by norm_num : (0:ℝ) ≤ 1.9954)
  have p := one_le_rpow s.large (by norm_num : (0:ℝ) ≤ 1.9954)
  have q := one_le_rpow s.large (by norm_num : (0:ℝ) ≤ 1.994)
  have e : (JoinScale.k L:ℝ)+2 ≤ 10*L^(1.994:ℝ) := by
    unfold L
    linarith only [s.k_bound.2,q]
  constructor
  · unfold width
    rw [← rpow_natCast (log (n:ℝ)) 3]
    push_cast
    linarith only [a,round.2.2,p]
  · have enough : 4*(r:ℝ)^2*((JoinScale.k L:ℝ)+2) ≤ (width n:ℝ) := by
      refine le_trans ?_ round.2.1
      have ab := mul_le_mul_of_nonneg_left e (show 0 ≤ 4*(r:ℝ)^2 by positivity)
      unfold L at ab ⊢
      linarith only [ab,b]
    exact le_trans (by exact_mod_cast enough : 4*r^2*(JoinScale.k L+2) ≤ width n) (by omega)

def Split {G Ω : Type*} [Group G] (f : G →* Perm Ω) (d : Gauge G) (n r : ℕ) (P : Finset Ω) :=
  ∀ Y : Finset Ω, ∃ T ⊆ Y \ P, T.card ≤ width n ∧ ∀ B ⊆ Y,
    Clique f d P T (radius n) B → B.card ≤ 1 ∨ r*B.card ≤ Y.card

universe u v
theorem refinement (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {G : Type u} {Ω : Type v} [Group G] [Finite G] [Fintype Ω]
      (f : G →* Perm Ω) (d : Gauge G), Fintype.card Ω ≤ n →
      (∀ x, d.dist x ≤ (n:ℝ)^(0.1:ℝ) → orderOf x ≤ n) →
      ∃ P : Finset Ω, (P.card:ℝ) ≤ 10008*(log (n:ℝ))^2 ∧ Split f d n r P := by
  filter_upwards [sparse.{u,v},widths r] with n t w
  intro G Ω _ _ _ f d degree low
  obtain ⟨P,c,thin⟩ := t f d degree low
  exact ⟨P,c,thin.refine w.1 w.2⟩

#print axioms refinement
end Vacancy
end
