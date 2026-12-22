import Reduction.AgreeBase

/-! A true answer for one array is either an agreement or a wrong answer
for the other array. Counting in both directions removes the need to
estimate intersections between sets of successful inputs. -/

noncomputable section
open Finset
namespace Babai.Alt.Agreement
open Classical Tails
variable {n m : ℕ} {D : Fin n → Finset (Fin n)} {L : ℝ}
    {V Y Z : ArrayG n (m+1)}

private lemma charge (same : key V Y = key V Z) (D : Fin n → Finset (Fin n)) :
    rightCount D V Y ≤
      ((univ.filter fun i : Fin n => (Y 0).val i = (Z 0).val i).card:ℝ) + wrongCount D V Z := by
  rw [rightCount, wrongCount, ← bit_sum,
    ← Equiv.sum_comp (V 0).val (fun i => bit ((Y 0).val i = (Z 0).val i)),
    ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases e : (Y 0).val ((V 0).val x) = (Z 0).val ((V 0).val x)
  · rw [bit_yes e]
    exact (bit_le _).trans (le_add_of_nonneg_right (bit_pos _))
  rw [bit_no e, zero_add]
  refine bit_mono fun hp => ⟨(transfer V Y Z).val x, ?_, ?_⟩
  · intro he
    have eq : (component V Z 0).val ((transfer V Y Z).val x) = (component V Y 0).val x :=
      congrArg (fun g : A n => g.val x) (key_eq same 0)
    rw [← he] at eq
    exact e eq.symm
  intro i
  have eq : (component V Z i).val ((transfer V Y Z).val x) = (component V Y i).val x :=
    congrArg (fun g : A n => g.val x) (key_eq same i)
  change (component V Z i).val ((transfer V Y Z).val x) ∈ _
  rw [eq]
  exact hp i

theorem clique (same : key V Y = key V Z) (hy : good D L V Y) (hz : good D L V Z) :
    close L (Y 0) (Z 0) := by
  have yz := charge same D
  have zy := charge same.symm D
  have eq : (univ.filter fun i : Fin n => (Z 0).val i = (Y 0).val i) =
      (univ.filter fun i : Fin n => (Y 0).val i = (Z 0).val i) :=
    filter_congr fun _ _ => eq_comm
  rw [eq] at zy
  unfold good score at hy hz
  unfold close
  linarith only [hy,hz,yz,zy]

end Babai.Alt.Agreement
end
