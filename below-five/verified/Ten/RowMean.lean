import Ten.CycleTypes
import Ten.LiveCycles

/-!
# Cost of the row comparison

One factor for the number of row types, one for the cycle moment
on the active rows. No independence of the coordinates in the state
space or of the letters is used here.
-/

open Finset Equiv
open scoped Classical MatrixOrder
noncomputable section
namespace Ten.Twist.Chains

variable {Ω X A : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype A]
    {p : Perm Ω} (T : Chains p A)

theorem books_bound {d : ℕ} (hd : Fintype.card Ω ≤ d*d) :
    Fintype.card T.Books ≤ (Fintype.card Ω + 1) ^
      ((2 * (2*d+1)) * Fintype.card A) := by
  unfold Books
  rw [Fintype.card_pi, pow_mul]
  calc
    _ ≤ ∏ _a : T.Active, (Fintype.card Ω + 1) ^ (2 * (2*d+1)) :=
      prod_le_prod fun a _ => type_bound (T.Fibre a) (Fintype.card_subtype_le _) hd
    _ ≤ _ := by
      rw [prod_const,card_univ]
      exact Nat.pow_le_pow_right (by positivity) (Fintype.card_subtype_le _)

theorem mean_bound {z : ℕ} (hz : 1 ≤ z) :
    ∑ h : T.Rows, z ^ live (T.hom h) T.size ≤
      (Fintype.card Ω + 1) ^ (z * Fintype.card A) * Fintype.card T.Rows := by
  calc
    _ ≤ ∑ h : T.Rows, z ^ (∑ a, cycles (h a)) :=
      sum_le_sum fun h _ => Nat.pow_le_pow_right hz (T.row_cycles h)
    _ = ∏ a : T.Active, ∑ g : Perm (T.Fibre a), z ^ cycles g := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun h _ => Finset.prod_pow_eq_pow_sum _ _ _
        |>.symm
    _ ≤ ∏ a : T.Active, ((Fintype.card Ω + 1) ^ z * Fintype.card (Perm (T.Fibre a))) :=
      prod_le_prod fun a _ => (cycle_mean _ z).trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.succ_le_succ (Fintype.card_subtype_le _)) _))
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const,card_univ,pow_mul]
      unfold Rows
      rw [Fintype.card_pi]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity)
        (Fintype.card_subtype_le _))

variable [Fintype X]

theorem estimate (π : Perm Ω →* Perm X) (K : Matrix X X ℝ) (pos : K.PosSemidef)
    (inv : ∀ g x y, K (π g x) (π g y) = K x y)
    {d z : ℕ} (hd : Fintype.card Ω ≤ d*d) (hz : 1 ≤ z) {M : ℝ} (hM : 0 ≤ M)
    (test : ∀ h : T.Rows, (tw π K (T.hom h))^2 ≤ M * z ^ live (T.hom h) T.size) :
    (tw π K p)^2 ≤ M * ((Fintype.card Ω : ℝ) + 1) ^
      ((2 * (2*d+1) + z) * Fintype.card A) := by
  let N : ℝ := Fintype.card Ω + (1 : ℝ)
  let u := (2 * (2*d+1)) * Fintype.card A
  let v := z * Fintype.card A
  have a : (Fintype.card T.Books : ℝ) ≤ N^u := by
    unfold N u
    exact_mod_cast T.books_bound hd
  have b : ∑ h : T.Rows, (z : ℝ) ^ live (T.hom h) T.size ≤
      N^v * Fintype.card T.Rows := by
    unfold N v
    exact_mod_cast T.mean_bound hz
  have hs : ∑ h : T.Rows, (tw π K (T.hom h))^2 ≤ M * (N^v * Fintype.card T.Rows) := by
    refine (sum_le_sum (fun h _ => test h)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left b hM
  apply le_of_mul_le_mul_left _ (card_pos T.Rows)
  calc
    _ ≤ _ := T.trace_bound π K pos inv
    _ ≤ N^u * (M * (N^v * Fintype.card T.Rows)) :=
      mul_le_mul a hs (by positivity) (by unfold N; positivity)
    _ = _ := by rw [add_mul (2 * (2*d+1)),pow_add]; unfold N u v; ring

end Ten.Twist.Chains

#print axioms Ten.Twist.Chains.estimate
