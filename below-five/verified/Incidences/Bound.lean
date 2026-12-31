import Incidences.Upper

/-!
# Summing the upper estimate including the diagonal terms
-/
open Finset Real Filter Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law Ten.Passage.Reduce
open Copies
open scoped Classical
noncomputable section
namespace Incidences
variable {n m q r : ℕ} {H K J M : Subgroup (A n)} {X Z : Finset (Fin n)}
    {U V W T : Finset (A n)} {a b u v p g : A n} {d : Gauge (A n)} {B R L D : ℝ}
    {x y z : Fin n} {f : Fin r → A n}
local notation "O" => Ten.LocalBreak.orbit

open ClassWalk (pair)

lemma Limits.slack (s : Limits n) :
    (n:ℝ)^(0.533:ℝ)*(n:ℝ)^(0.15:ℝ) ≤ n := by
  rw [← rpow_add (zero_lt_one.trans_le s.one)]
  simpa using rpow_le_rpow_of_exponent_le s.one (by norm_num : (0.533:ℝ)+0.15 ≤ 1)

lemma budget (s : Limits n) (t : ClassWalk.Tests d H f) (sp : Sparse d)
    (a : p ∈ H) (b : testable d H p) (j : Fin r) :
    (∑ i, ∑ x, meet p (pair f i j) x) * (n:ℝ)^(0.15:ℝ) ≤
      (n:ℝ)*r*(2+n*hit (p=1)) := by
  have c : d.dist p ≤ 2*(n:ℝ)^(0.85:ℝ) := by
    have l : d.dist p ≤ (n:ℝ)^(0.85:ℝ) := by
      rcases b with l|l
      · exact l.trans (rpow_le_rpow_of_exponent_le s.one (by norm_num))
      exact l _ a
    exact l.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have short (i : Fin r) : d.dist (pair f i j) ≤ 2*(n:ℝ)^(0.96:ℝ) :=
    (d.triangle _ _).trans (by rw [d.rev,two_mul]; exact add_le_add (t.short i) (t.short j))
  have u := sum_le_sum (s:=univ) fun i _ => meet_le sp s c (short i)
  rw [sum_add_distrib, ←mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  apply (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (n:ℝ)^(0.15:ℝ))).trans
  rw [add_mul,mul_assoc,mul_assoc (r:ℝ)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (count t s a b j) (Nat.cast_nonneg n))
    (mul_le_mul_of_nonneg_left s.slack (Nat.cast_nonneg r))).trans
  exact le_of_eq (by ring)

set_option maxHeartbeats 250000 in
theorem upper (s : Limits n) (t : ClassWalk.Tests d H f) (sp : Sparse d)
    (sub : acts U H) (large : n < U.card)
    (cheap : (∀ u ∈ U, d.dist u ≤ (n:ℝ)^(0.49:ℝ)) ∨ InnerClass.Full d H) :
    (∑ x, mass U f x) * (n:ℝ)^(0.15:ℝ) ≤ 3*((n:ℝ)*r^2*(U.card:ℝ)^2) := by
  have part (u : A n) (hu : u ∈ U) (v : A n) (hv : v ∈ U) (j : Fin r) :
      (∑ i, ∑ x, meet (v⁻¹*u) (pair f i j) x) * (n:ℝ)^(0.15:ℝ) ≤
        (n:ℝ)*r*(2+n*hit (v=u)) := by
    rw [←inv_mul_eq_one]
    apply budget s t sp (H.mul_mem (H.inv_mem (sub _ hv)) (sub _ hu))
    rcases cheap with h|h
    · left
      exact (d.triangle _ _).trans (by rw [d.rev]; apply le_trans _ s.cheap
                                       rw [two_mul]; exact add_le_add (h _ hv) (h _ hu))
    exact .inr h
  have diag (u : A n) (hu : u ∈ U) : ∑ v ∈ U, hit (v=u) = 1 := by
    rw [sum_eq_single_of_mem u hu (fun v _ e => hit_no e),hit_yes rfl]
  have per (u : A n) (hu : u ∈ U) :
      ∑ v ∈ U, ∑ _j : Fin r, (n:ℝ)*r*(2+n*hit (v=u)) ≤ 3*((n:ℝ)*r^2*U.card) := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,sum_add_distrib,
      diag u hu]
    have e : (n:ℝ) ≤ U.card := by exact_mod_cast large.le
    linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (n:ℝ)*r^2)]
  have bound := sum_le_sum (s:=U) fun u hu => sum_le_sum (s:=U) fun v hv =>
    sum_le_sum (s:=univ) fun j _ => part u hu v hv j
  rw [straighten]
  have v := bound.trans (sum_le_sum per)
  rw [sum_const,nsmul_eq_mul] at v
  simp only [←sum_mul] at v
  exact v.trans (le_of_eq (by ring))

end Incidences
end
