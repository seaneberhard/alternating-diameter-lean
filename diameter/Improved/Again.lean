import Improved.Small

/-! # Enlarging twice and taking the union -/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

lemma off_count (G : Arcs n) (W E : Finset (Fin n)) (σ : Sym n) :
    (#(before G W σ \ E):ℝ) = ∑ x ∈ Eᶜ, bit (x ∈ before G W σ) := by
  rw [bit_sum]
  congr 2
  ext
  simp [and_comm]

lemma outside_neighbours (a : Diagram P G H d) (h : Sample μ)
    (W E : Finset (Fin n)) (inW : W ⊆ E)
    (size : E.card ≤ 2*(W.card*d)) :
    ∃ v ∈ B, (1-5*δ n-6*expected W d)*(expected W d*n) ≤
      (#(before G W v.val \ E):ℝ) := by
  obtain ⟨v,hv,q⟩ := Initial.maximum μ (fun v => (#(before G W v.val \ E):ℝ))
  refine ⟨v,hv,le_trans ?_ q⟩
  have e := sum_le_sum (s:=Eᶜ) fun _ hx => (a.aimG h _).chance_before h (W:=W) (fun x => (mem_compl.mp hx) (inW x))
  simp only [off_count,μ.linear_sum Eᶜ (fun x v => bit (x ∈ before G W v.val))]
  apply le_trans _ e
  rw [sum_const,nsmul_eq_mul]
  have c : ((Eᶜ).card:ℝ) = n-(E.card:ℝ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast (by rw [add_comm,card_add_card_compl,Fintype.card_fin] :
      Eᶜ.card + E.card = n)
  rw [c]
  have z := expected_nn W d
  have w : (E.card:ℝ) ≤ 2*(expected W d*n) := by
    rw [expected_total a.tall]
    exact_mod_cast size
  linarith only [mul_le_mul_of_nonneg_right w z,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) E.card) (sq_nonneg (expected W d)),
    mul_nonneg (tiny a.tall).1.le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) E.card) z)]

namespace Scene
variable (o : Scene S r)
include o

theorem other {E : Finset (Fin n)} (inW : W ⊆ E) (size : E.card ≤ 2*(W.card*o.d))
    (b : Preserved S (n:ℝ) T W) :
    ∃ Z U, Advance S T Z U ∧
      (1-5*δ n-6*expected W o.d)*(expected W o.d*n) ≤ (#(U \ E):ℝ) ∧
      U.card ≤ W.card*o.d := by
  obtain ⟨v,hv,m⟩ := outside_neighbours o.diag o.sample W E inW size
  have shift (g : A n) (hg : g ∈ ball S r) (pin : Pins g (o.P.image v.val.symm))
      (w : ∀ i ∈ W, g.val i ∈ W) (x : Fin n) (hx : x ∈ before o.G W v.val) :
      g.val x ∈ before o.H W v.val := by
    obtain ⟨i,hi,e⟩ := before_iff.mp hx
    exact before_iff.mpr ⟨_,w _ hi,o.shifts hv hg pin e⟩
  obtain ⟨Z,U,q,a,c⟩ := o.make b v (by have := o.pins;omega) shift
  exact ⟨Z,U,q,m.trans (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff a (Subset.refl _)))),
    (card_le_card c).trans (before_cap o.diag.bounded W _)⟩

end Scene

end Diameter250.Initial
