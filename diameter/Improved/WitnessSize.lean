import Improved.Witness
import Improved.PositivePart

/-!
# A positive fraction of relabellings supply many witnesses
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}
variable {F F' J J' : Rows n}
variable {K M : ℝ}
namespace Kit
variable (D : Kit S r a s K b) {w : Trial n}


def points (Y : Finset (Fin n)) (y z : Fin n) (g : A n) :=
  witness (label g D.F) (label g D.J) Y y z

lemma column_size (y : Fin n) :
    (1-1/100-1/(n:ℝ))*a ≤ D.μ.mean (fun g => ((col (label g D.F) y).card:ℝ)) := by
  have cf := (D.cap.down D.valid.sub).flip
  have e : (1-1/100:ℝ)*n*a ≤ total (col D.F) := by rw [total_col];exact D.enough
  have t := singleton_density D.draw cf D.width.le e
  simp only [label_col,label,pull_size]
  exact t.trans (D.draw.pick y (fun x => ((col D.F x).card:ℝ))
    (fun _ => Nat.cast_nonneg _)).1

lemma plenty (hy : (99/100:ℝ)*n ≤ Y.card) (hs : 100 ≤ s) (yz : y ≠ z) :
    (3/4)*a ≤ D.μ.mean (fun g => ((D.points Y y z g).card:ℝ)) := by
  have w := D.μ.mono (fun g _ => witness_count (label_sub g D.valid.sub) Y y z)
  simp only [label_col] at w
  rw [D.μ.mean_add,D.μ.mean_add] at w
  have l := D.column_size y
  simp only [label_col] at l
  have h := l.trans w
  have u := commonMean D.draw D.cap.flip yz
  have v := little_outside D.draw (D.cap.down D.valid.sub) D.width.le D.simple hy y
  have np := D.draw.tall.pos
  have t : 2*a^2/n ≤ a/50 := by
    rw [div_le_iff₀ np,← D.factor]
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg a)]
  have e : 1/(n:ℝ) ≤ 1/100 := by rw [div_le_iff₀ np];linarith only [D.draw.tall.huge]
  unfold points
  linarith only [h,u,v,t,mul_le_mul_of_nonneg_right e D.width.le,D.width]

lemma many_witnesses (hy : (99/100:ℝ)*n ≤ Y.card) (hs : 100 ≤ s) (yz : y ≠ z) :
    D.μ.prob (fun g => ¬ a/4 ≤ ((D.points Y y z g).card:ℝ)) ≤ 1/2 := by
  let P := fun g => ¬ a/4 ≤ ((D.points Y y z g).card:ℝ)
  have c := D.plenty hy hs yz
  have e : (3*a/4) * D.μ.prob P ≤
      D.μ.mean (fun g => a-((D.points Y y z g).card:ℝ)) := by
    apply D.μ.markov
    · intro g _
      exact sub_nonneg.mpr (witness_cap ((D.cap.down D.valid.sub).renamed g) _ _ _ _)
    intro g _ h
    linarith only [not_le.mp h]
  rw [D.μ.mean_sub,D.μ.const] at e
  change D.μ.prob P ≤ _
  apply le_of_mul_le_mul_left _ D.width
  linarith only [c,e,D.width]

end Kit

end Diameter250.Initial.Duo
