import Improved.Neighbours

/-!
# The intersection operation

One good row suffices. The expected squared deviations for the two graphs
are added, so the same permutation works for the lower and upper bounds.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {budget : ℕ}
variable {B : Finset (A n)} {μ : Babai.Law B}
variable {Y : Sym n → Finset (Fin n)} {U : Finset (Fin n)} {i j l : Fin n}

lemma Target.variance (a : Target μ T Y d (fine n)) (h : Sample μ (fine n) budget) (w : ∀ i ∈ W, i ∉ T) :
    μ.mean (fun v => (tally Y W v.val - expected W d)^2) ≤
      2*expected W d+17*fine n*(expected W d)^2 := by
  have t := h.bounds
  have z := expected_nn W d
  have q : 0 ≤ (1+3*fine n)*expected W d := mul_nonneg (by linarith only [t.1]) z
  have b := (a.second_hi h w).trans (mul_le_mul_of_nonneg_left (a.mean_hi h w)
    (by positivity))
  have y := a.mean_lo h w
  rw [μ.deviation (fun v => tally Y W v.val)]
  linarith only [b,mul_le_mul_of_nonneg_left y z,
    mul_le_mul_of_nonneg_right t.2 z,z,mul_le_mul_of_nonneg_right t.2
      (mul_nonneg t.1.le (sq_nonneg (expected W d))),
    mul_nonneg t.1.le (sq_nonneg (expected W d))]

def cut (W D : Finset (Fin n)) (σ : Sym n) := W.filter fun i => σ i ∈ D

lemma cut_size (W D : Finset (Fin n)) (σ : Sym n) :
    ((cut W D σ).card:ℝ) = tally (fun _ => D) W σ := (bit_sum W (fun i => σ i ∈ D)).symm

lemma bound_size {a b z : ℝ} (hn : Tall n) (p : 0 ≤ z)
    (v : a^2+b^2 ≤ 4*z+34*fine n*z^2) :
    |a| ≤ 2*√z+6*δ n*z ∧ |b| ≤ 2*√z+6*δ n*z := by
  have l := (tiny hn).1
  have g : fine n ≤ (δ n)^2 := by
    rw [fine,←inv_pow]
    exact pow_le_pow_left₀ (by have := hn.plus;positivity) (inverse_le hn) _
  have bnd := mul_le_mul_of_nonneg_right g (sq_nonneg z)
  have m : a^2+b^2 ≤ (2*√z+6*δ n*z)^2 := by
    linarith only [v,bnd,Real.sq_sqrt p,
      show 0 ≤ √z*δ n*z by positivity,show 0 ≤ (δ n)^2*z^2 by positivity]
  constructor
  · exact abs_le.mpr <| abs_le_of_sq_le_sq' ((le_add_of_nonneg_right (sq_nonneg _)).trans m) (by positivity)
  exact abs_le.mpr <| abs_le_of_sq_le_sq' ((le_add_of_nonneg_left (sq_nonneg _)).trans m) (by positivity)

lemma fixed_var {D : Finset (Fin n)} (a : Target μ ∅ (fun _ => D) d)
    (h : Sample μ (fine n)) (W : Finset (Fin n)) :
    (1-4*δ n)*expected W d ≤ expected W D.card ∧ expected W D.card ≤ expected W d ∧
    μ.mean (fun v => (((cut W D v.val).card:ℝ) - expected W D.card)^2) ≤
      2*expected W d+17*fine n*(expected W d)^2 := by
  have t := h.bounds.1
  have c : Target μ ∅ (fun _ => D) D.card (fine n) := by
    refine ⟨a.small,a.reads,fun _ => le_rfl,a.clean,?_⟩
    rw [μ.const]
    linarith only [mul_nonneg t.le (Nat.cast_nonneg (α:=ℝ) D.card)]
  have u : expected W D.card ≤ expected W d := by
    have := a.upper 1
    unfold expected
    gcongr
  refine ⟨?_,u,?_⟩
  · have y := a.large
    rw [μ.const] at y
    unfold expected
    rw [mul_left_comm,← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right y (by positivity)) (by positivity)
  simp only [cut_size]
  apply (c.variance h (W:=W) (by simp)).trans
  have z := expected_nn W D.card
  gcongr

lemma both_rows {D E : Finset (Fin n)}
    (a : Target μ ∅ (fun _ => D) d) (b : Target μ ∅ (fun _ => E) d)
    (h : Sample μ (fine n)) (W : Finset (Fin n)) :
    ∃ v ∈ B, ∀ U : Finset (Fin n), cut W D v.val ⊆ U → U ⊆ cut W E v.val →
      |(U.card:ℝ)-expected W d| ≤ 2*√(expected W d)+10*δ n*expected W d := by
  let f (X : Finset (Fin n)) (v : A n) := (((cut W X v.val).card:ℝ)-expected W X.card)^2
  obtain ⟨v,hv,t⟩ := Initial.minimum μ (fun v => f D v+f E v)
  rw [μ.mean_add] at t
  obtain ⟨lo,_,s⟩ := fixed_var a h W
  obtain ⟨_,hi,m⟩ := fixed_var b h W
  have c : f D v+f E v ≤ 4*expected W d+34*fine n*(expected W d)^2 :=
    t.trans ((add_le_add s m).trans_eq (by ring))
  obtain ⟨l,r⟩ := bound_size h.tall (expected_nn W d)
    (a:=((cut W D v.val).card:ℝ)-expected W D.card)
    (b:=((cut W E v.val).card:ℝ)-expected W E.card) c
  refine ⟨v,hv,?_⟩
  intro U h₁ h₂

  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp l).1,lo,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h₁)]
  linarith only [(abs_le.mp r).2,hi,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h₂),
    mul_nonneg (tiny h.tall).1.le (expected_nn W d)]

end Diameter250.Initial
