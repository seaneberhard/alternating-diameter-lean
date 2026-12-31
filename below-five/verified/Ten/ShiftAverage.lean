import Ten.Compression

/-!
# Averaging over a subgroup of slots

Assume that after multiplying a permutation p by any i(h), a further
permutation k(h) on other slots restores the original conjugacy class.
The choice k(h) may depend on h in any way. The function F below is a
coefficient of a central vector, for example a trace with positive weights.
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Ten.Twist
variable {G H B : Type*} [Group G] [Group H] [Fintype H] [Fintype B]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R : Action G E} (M : Mirror R)

def restrict (R : Action G E) (i : H →* G) (realH : ∀ h : H, ∃ g, g * h * g⁻¹ = h⁻¹) : Action H E where
  act := R.act.comp i
  orth h := R.orth (i h)
  inverse := realH

def submirror (i : H →* G) (realH : ∀ h : H, ∃ g, g * h * g⁻¹ = h⁻¹) :
    Mirror (restrict (R:=R) i realH) where
  right h := M.right (i h)
  orth h := M.orth (i h)
  comm a h := M.comm (i a) (i h)

def shifts (i : H →* G) (realH : ∀ h : H, ∃ g, g * h * g⁻¹ = h⁻¹) (p : G)
    (k : H → G) (comm : ∀ h g, i g * k h = k h * i g) :
    Data (submirror M i realH) where
  V h := R.act (k h)
  Z := M.right p⁻¹
  orthV h := R.orth (k h)
  orthZ := M.orth _
  vh h g x := by
    change R.act (i g) (R.act (k h) x) = R.act (k h) (R.act (i g) x)
    rw [← R.compose, ← R.compose, comm]
  vj h g x := (M.comm (i g) (k h) x).symm
  zh g := M.comm p⁻¹ (i g)

theorem average [FiniteDimensional ℝ E]
    (i : H →* G) (realH : ∀ h : H, ∃ g, g * h * g⁻¹ = h⁻¹)
    (f : B → H) (classes : ∀ x, ∃ b g, g * f b * g⁻¹ = x)
    (p : G) (k : H → G) (comm : ∀ h g, i g * k h = k h * i g)
    (conj : ∀ h, ∃ a, p * (i h * k h) = a*p*a⁻¹)
    {x : E} (cent : M.Central x) (F : G → ℝ) (trace : ∀ g, F g = ⟪R.act g x,x⟫) :
    (Fintype.card H : ℝ) * (F p)^2 ≤ Fintype.card B * ∑ h, (F (i h))^2 := by
  let D := shifts M i realH p k comm
  have left (h : H) : ⟪D.Y h x,D.Z x⟫ = F p := by
    obtain ⟨a,ha⟩ := conj h
    change ⟪R.act (i h) (R.act (k h) x), M.right p⁻¹ x⟫ = _
    rw [← cent, ← R.compose, ← R.adj, ← R.compose, ha, M.same cent cent, trace]
  have right (h : H) : ⟪(restrict (R:=R) i realH).act h x,x⟫ = F (i h) :=
    (trace _).symm
  have h0 : (submirror M i realH).Central x := fun g => cent (i g)
  have e := D.compress f classes h0
  simp only [left, right, sum_const, card_univ, nsmul_eq_mul, mul_pow] at e
  apply le_of_mul_le_mul_left _ (card_pos H)
  convert e using 1 <;> ring

end Ten.Twist

#print axioms Ten.Twist.average
