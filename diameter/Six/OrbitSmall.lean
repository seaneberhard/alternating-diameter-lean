import Six.OrbitCycle

/-! Probability of a failed small-block prescription, paper.tex lines
494–501. We count blocks containing the desired cycle. -/
noncomputable section
open Equiv Finset Real Classical
open Six.OrbitCycle

namespace Six.OrbitSmall

variable {m N d s k : ℕ}

abbrev Samples (d m : ℕ) := Fin d → Perm (Fin (2*m))

def Good (s : ℕ) (z : Samples d m) :=
  (∀ i : Fin m, ∃ j, Hit (2*(i.val+1)) (z j)) ∧
  s ≤ (univ.filter fun j => Hit (2*m) (z j)).card

def loss (d s m : ℕ) :=
  (m:ℝ) * exp (-(d:ℝ)/(2*m)) + 2^s * exp (-(d:ℝ)/(4*m))

lemma miss (i : Fin m) :
    (unif (Samples d m)).pr (fun z => ∀ j, ¬Hit (2*(i.val+1)) (z j)) ≤
      exp (-(d:ℝ)/(2*m)) := by
  have p := chance (k:=2*(i.val+1)) (N:=2*m) (by omega) (by omega)
  push_cast at p
  rw [pr_unif_forall (fun g => ¬ Hit (2*(i.val+1)) g), Fintype.card_fin]
  have h : (unif (Perm (Fin (2*m)))).pr (fun g => ¬ Hit (2*(i.val+1)) g) ≤
      exp (-1 / (2*m:ℝ)) := by
    rw [Law.pr_not,neg_div]
    exact (by linarith only [p] : _ ≤ -(1/(2*m:ℝ)) + 1).trans (add_one_le_exp _)
  refine (pow_le_pow_left₀ (Law.pr_nonneg _ _) h d).trans ?_
  rw [← exp_nat_mul]
  exact le_of_eq (congrArg exp (by ring))

lemma short (hm : 0 < m) :
    (unif (Samples d m)).pr
      (fun z => (univ.filter fun j => Hit (2*m) (z j)).card < s) ≤
      2^s * exp (-(d:ℝ)/(4*m)) := by
  let f := fun g : Perm (Fin (2*m)) => if Hit (2*m) g then (1/2:ℝ) else 1
  have pos (g) : 0 ≤ f g := by unfold f; split <;> norm_num
  have h : (unif _).ex f ≤ exp (-1 / (4*m:ℝ)) := by
    have p := chance (show 0 < 2*m by omega) le_rfl
    push_cast at p
    unfold f
    rw [Law.ex_ite]
    refine le_trans ?_ (add_one_le_exp _)
    rw [show -1 / (4*m:ℝ) = -(1/(2*m:ℝ))/2 by ring]
    linarith only [p]
  let F := fun z : Samples d m => 2^s * ∏ j, f (z j)
  refine ((unif _).pr_le_ex (φ:=F)
    (fun z => mul_nonneg (by positivity) (prod_nonneg fun j _ => pos _)) ?_).trans ?_
  · intro z hz
    unfold F f
    rw [← prod_filter,prod_const,one_div,inv_pow,← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hz.le)
  unfold F
  rw [Law.ex_const_mul,ex_unif_prod (fun _ : Fin d => f),prod_const,card_univ,Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ((unif _).ex_nonneg f pos) h d).trans ?_)
    (by positivity)
  rw [← exp_nat_mul]
  exact le_of_eq (congrArg exp (by ring))

theorem probability (hm : 0 < m) :
    (unif (Samples d m)).pr (fun z => ¬Good s z) ≤ loss d s m := by
  have all := (unif (Samples d m)).pr_exists_le_card_mul_const (miss (m:=m) (d:=d))
  rw [Fintype.card_fin] at all
  refine ((unif _).pr_le_add ?_).trans (add_le_add all (short hm))
  intro z hz
  unfold Good at hz
  by_cases e : ∀ i : Fin m, ∃ j, Hit (2*(i.val+1)) (z j)
  · exact Or.inr (lt_of_not_ge (fun h => hz ⟨e,h⟩))
  · push Not at e
    exact Or.inl e

end Six.OrbitSmall
