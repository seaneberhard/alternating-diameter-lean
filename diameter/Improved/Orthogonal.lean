import Reduction.Patterns

/-!
# Projection onto a harmonic suffix

We work on the ordinary tuple space, extending a function by zero when
its argument meets the prescribed prefix. The projection is for the
counting inner product. Below we will also need bounds in the sup and
sum norms, so we include the symmetry argument explicitly.
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt
open Classical
namespace Diameter250.Split
variable {n p q k : ℕ} {P : Tuples n p} {u v w : Tuples n q → ℝ}

def Valid (P : Tuples n p) (u : Tuples n q → ℝ) := Harmonic u ∧ Avoids P u

lemma Valid.add (a : Valid P u) (b : Valid P v) (t : ℝ) :
    Valid P (fun x => u x + t*v x) := by
  constructor
  · intro i hi e
    funext x
    have l := congrFun (a.1 i hi e) x
    have r := congrFun (b.1 i hi e) x
    simp only [Babai.marginal,Pi.zero_apply] at l r ⊢
    simp_rw [mul_add,mul_left_comm _ t,sum_add_distrib,←mul_sum,l,r,mul_zero,add_zero]
  intro y hy i j e
  exact hy (by dsimp; rw [not_ne_iff.mp (fun h => a.2 y h i j e),
    not_ne_iff.mp (fun h => b.2 y h i j e),mul_zero,add_zero])

lemma valid_zero (P : Tuples n p) : Valid P (0 : Tuples n q → ℝ) := by
  constructor
  · intro _ _ _
    ext
    simp [Babai.marginal]
  exact fun _ h => (h rfl).elim

lemma valid_closed (P : Tuples n p) :
    IsClosed {u : Tuples n q → ℝ | Valid P u} := by
  have e : {u : Tuples n q → ℝ | Valid P u} =
      {u | Harmonic u} ∩ {u | ∀ y i j, P i = y j → u y = 0} := by
    ext u
    exact and_congr_right fun _ => Iff.intro
      (fun a y i j eq => not_ne_iff.mp (fun h => a y h i j eq))
      (fun a y h i j eq => h (a y i j eq))
  rw [e]
  apply IsClosed.inter
  · unfold Harmonic
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    apply isClosed_iInter
    intro e
    apply isClosed_eq _ continuous_const
    apply continuous_pi
    intro y
    exact continuous_finsetSum _ (fun x _ => continuous_const.mul (continuous_apply x))
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply y) continuous_const

lemma bounded (P : Tuples n p) (u : Tuples n q → ℝ) :
    IsCompact {w | Valid P w ∧ energy (u-w) ≤ energy u} := by
  let b : ℝ := √(energy u)
  have cube : IsCompact {w : Tuples n q → ℝ | ∀ i, w i ∈ Set.Icc (u i-b) (u i+b)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  refine cube.of_isClosed_subset ((valid_closed P).inter
    (isClosed_le (energy_continuous.comp (continuous_const.sub continuous_id)) continuous_const)) ?_
  intro w hw i
  have y := abs_le.mp (Real.le_sqrt_of_sq_le (show |(u-w) i|^2 ≤ energy u by rw [sq_abs];exact (coord_sq (u-w) i).trans hw.2))
  simp only [Pi.sub_apply] at y
  unfold b
  exact ⟨by linarith,by linarith⟩

structure Projects (P : Tuples n p) (u w : Tuples n q → ℝ) : Prop where
  sub : Valid P w
  rule : ∀ v, Valid P v → pairing (u-w) v = 0

theorem projects (P : Tuples n p) (u : Tuples n q → ℝ) : ∃ w, Projects P u w := by
  have ne : {w | Valid P w ∧ energy (u-w) ≤ energy u}.Nonempty :=
    ⟨0,valid_zero P,by simp⟩
  obtain ⟨w,hw,minimal⟩ := (bounded P u).exists_isMinOn ne
    (energy_continuous.comp (continuous_const.sub continuous_id)).continuousOn
  have best (v) (b : Valid P v) : energy (u-w) ≤ energy (u-v) := by
    rcases le_total (energy (u-v)) (energy u) with h|h
    · exact minimal (show v ∈ {w | Valid P w ∧ energy (u-w) ≤ energy u} from ⟨b,h⟩)
    exact hw.2.trans h
  refine ⟨w,hw.1,?_⟩
  intro v hv
  apply linear_term (energy_nonneg v)
  intro t
  have a := best _ (Valid.add hw.1 hv t)
  rw [show u - (fun x => w x + t*v x) = fun x => (u-w) x + (-t)*v x by
    ext; simp only [Pi.sub_apply]; ring,energy_sum] at a
  linarith only [a]

lemma Projects.energy_le (a : Projects P u w) : energy w ≤ energy u := by
  have l : pairing u w = energy w := by
    have v := a.rule _ a.sub
    simp only [pairing,Pi.sub_apply,sub_mul,sum_sub_distrib] at v
    rw [←pairing_self]
    exact sub_eq_zero.mp v
  have y := pairing_sq u w
  rw [l] at y
  nlinarith only [y,energy_nonneg u]

lemma Projects.complement (a : Projects P u w) (b : Valid P v) :
    Projects P (v-u) (v-w) := by
  have e : v-w = fun x => v x + (-1)*w x := by ext; simp [sub_eq_add_neg]
  refine ⟨e.symm ▸ b.add a.sub (-1),?_⟩
  intro z hz
  rw [show v-u-(v-w) = -(u-w) by abel]
  simpa only [pairing,Pi.neg_apply,neg_mul,sum_neg_distrib,neg_zero] using
    congrArg Neg.neg (a.rule z hz)

end Diameter250.Split
