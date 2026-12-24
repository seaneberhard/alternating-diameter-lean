import Improved.Weighted

/-!
# Short words from a pointwise probability lower bound

We truncate the distance from the starting point just beyond the
proposed bound. Even transitivity of the action is unnecessary.
-/
noncomputable section
open Real Equiv Finset GroupDiameter Vtlean.NonVN Babai.Alt
namespace Diameter250.Walk
variable {n m : ℕ} {S : Finset (A n)} {r z D H : ℝ}
    {X : Type} [MulAction (Perm (Fin n)) X] {μ : Law (Perm (Fin n))}

lemma distance (S : Finset (A n)) (x : X) (hr : 0 ≤ r) (D : ℝ) :
    ∃ d : X → ℝ, d x = 0 ∧
      (∀ a ∈ ball S r, ∀ y, |d (a.val⁻¹ • y) - d y| ≤ 1) ∧
      ∀ y, d y ≤ D → ∃ g ∈ ball S (D*r), g.val • x = y := by
  classical
  let P (y : X) (i : ℕ) := D < (i:ℝ) ∨ ∃ g ∈ ball S (i*r), g.val • x = y
  have ex (y : X) : ∃ i, P y i := by
    obtain ⟨j,hj⟩ := exists_nat_gt D
    exact ⟨j,Or.inl hj⟩
  let d (y : X) := Nat.find (ex y)
  have at_y (y : X) : P y (d y) := Nat.find_spec (ex y)
  have edge (a : A n) (ha : a ∈ ball S r) (y : X) : (d (a.val • y):ℝ) ≤ (d y:ℝ)+1 := by
    rw [←Nat.cast_succ]
    apply Nat.cast_le.mpr
    apply Nat.find_min'
    rcases at_y y with far|⟨g,hg,e⟩
    · exact Or.inl (far.trans (Nat.cast_lt.mpr (Nat.lt_succ_self _)))
    right
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    refine ⟨a*g,mem_ball_mul hr (by positivity) ha hg,?_⟩
    change (a.val*g.val) • x = _
    rw [mul_smul,e]
  refine ⟨fun y => d y,?_,?_,?_⟩
  · have zero : d x ≤ 0 := Nat.find_min' (ex x) (show P x 0 from
      Or.inr ⟨1,one_ball _ _,show (1:Perm (Fin n)) • x = x from one_smul _ _⟩)
    change (d x:ℝ) = 0
    exact_mod_cast (Nat.eq_zero_of_le_zero zero)
  · intro a ha y
    have u := edge a ha (a.val⁻¹ • y)
    rw [smul_inv_smul] at u
    have v : (d (a.val⁻¹ • y):ℝ) ≤ (d y:ℝ)+1 := edge a⁻¹ (mem_ball_inv ha) y
    exact abs_le.mpr ⟨by linarith only [u],by linarith only [v]⟩
  intro y le
  obtain ⟨g,hg,e⟩ := (at_y y).resolve_left (not_lt.mpr le)
  exact ⟨g,ball_mono (mul_le_mul_of_nonneg_right le hr) hg,e⟩

variable [Fintype X]

theorem short_word (hr : 0 ≤ r)
    (support : ∀ a ∈ μ.support, ∃ g ∈ ball S r, g.val = a)
    {x y : X} (lower : exp (-H) ≤ (symmetrize μ ^ m).pr (fun a => a • x = y))
    (hz : 0 < z) (small : z ≤ 1) (bill : m*(2*z^2)+2*H ≤ z*D) :
    ∃ g ∈ ball S (D*r), g.val • x = y := by
  obtain ⟨d,start,edge,stop⟩ := distance S x hr D
  let h := fun u => -z*d u
  have lip : ∀ a ∈ μ.support, ∀ u, |h (a⁻¹ • u)-h u| ≤ z := by
    intro a ha u
    obtain ⟨g,hg,rfl⟩ := support a ha
    unfold h
    rw [←mul_sub,abs_mul,abs_neg,abs_of_pos hz]
    exact mul_le_of_le_one_right hz.le (edge g hg u)
  have cap := point μ h small lip m x y
  unfold h at cap
  rw [start,mul_zero,exp_zero,one_mul] at cap
  have cost := (pow_le_pow_left₀ (exp_pos _).le lower 2).trans cap
  rw [sq,←exp_add,exp_le_exp] at cost
  exact stop y (le_of_mul_le_mul_left (by linarith only [cost,bill]) hz)

end Diameter250.Walk
