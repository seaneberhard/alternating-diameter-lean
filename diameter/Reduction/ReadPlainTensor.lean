import Reduction.ReadPlainLow
import Reduction.DirectTail

/-! The relative error for each tensor coordinate can be summed under
the exact law. Cauchy–Schwarz then bounds the entire comparison by ε. -/
noncomputable section
open Finset
namespace Babai.Alt.Reading.Plain
open Classical Direct

variable {n p q k : ℕ} {B C : Finset (A n)} {μ : Law B} {ν : Law C}
  {ε : ℝ} {u : Tuples n q → ℝ}

private def Compressed (P : Tuples n p) (k : ℕ) (g : A n → ℝ) : Prop :=
  ∃ b, b ≤ k ∧ ∃ (z : Tuples n b) (f : Tuples n b → ℝ),
    Avoids P f ∧ ∀ v : A n, f (v • z) = g v

/-- Take the union of the two lists. Every label belongs to at least one
factor, which preserves the vanishing condition at the prefix. -/
private lemma compress_mul {P : Tuples n p} {k l : ℕ} {g h : A n → ℝ}
    (hg : Compressed P k g) (hh : Compressed P l h) :
    Compressed P (k+l) (fun v => g v * h v) := by
  obtain ⟨a, ha, x, f, ofx, ef⟩ := hg
  obtain ⟨b, hb, y, t, oty, et⟩ := hh
  let X := univ.image x
  let Y := univ.image y
  let U := X ∪ Y
  have cx : X.card = a := by simp [X, card_image_of_injective _ x.injective]
  have cy : Y.card = b := by simp [Y, card_image_of_injective _ y.injective]
  have size : U.card ≤ k+l := (card_union_le X Y).trans (by omega)
  let e := U.equivFin.symm
  let z : Tuples n U.card := e.toEmbedding.trans (Function.Embedding.subtype _)
  have left (i : Fin a) : x i ∈ U := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have right (i : Fin b) : y i ∈ U := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  let r : Tuples U.card a :=
    ⟨fun i => e.symm ⟨x i,left i⟩, fun _ _ h => x.injective (congrArg Subtype.val (e.symm.injective h))⟩
  let s : Tuples U.card b :=
    ⟨fun i => e.symm ⟨y i,right i⟩, fun _ _ h => y.injective (congrArg Subtype.val (e.symm.injective h))⟩
  have rx (i : Fin a) : z (r i) = x i := congrArg Subtype.val (e.apply_symm_apply ⟨x i,left i⟩)
  have sy (i : Fin b) : z (s i) = y i := congrArg Subtype.val (e.apply_symm_apply ⟨y i,right i⟩)
  refine ⟨U.card, size, z, fun w => f (face r w) * t (face s w), ?_, ?_⟩
  · intro w ne i j
    obtain ⟨hf,ht⟩ := mul_ne_zero_iff.mp ne
    have hj : z j ∈ U := (e j).property
    rcases mem_union.mp hj with h₁ | h₂
    · obtain ⟨d,_,hd⟩ := mem_image.mp h₁
      rw [← z.injective ((rx d).trans hd)]
      exact ofx _ hf i d
    · obtain ⟨d,_,hd⟩ := mem_image.mp h₂
      rw [← z.injective ((sy d).trans hd)]
      exact oty _ ht i d
  · intro v
    have ex : face r z = x := Function.Embedding.ext rx
    have ey : face s z = y := Function.Embedding.ext sy
    simp only [face_action, ex, ey, ef, et]

private lemma compress_vec (P : Tuples n p) (off : Avoids P u)
    (x : Vec n q) : Compressed P (4*q) (fun v => vec u v x) := by
  have single (a : Tuples n q) : Compressed P q (fun v => u (v • a)) :=
    ⟨q, le_rfl, a, u, off, fun v => rfl⟩
  rw [show 4*q = (q+q)+(q+q) by omega]
  exact compress_mul (compress_mul (single x.1.1) (single x.1.2))
    (compress_mul (single x.2.1) (single x.2.2))

/-- The absolute coordinate products pair the fourth powers of |u|.
The same Cauchy–Schwarz bound therefore applies after taking moduli. -/
private lemma abs_dot4 (norm : energy u ≤ 1) (w v : A n) :
    (∑ x, |vec u w x| * |vec u v x|) ≤ 1 := by
  have hu : energy (fun x => |u x|) ≤ 1 := by simpa only [energy, sq_abs] using norm
  simpa only [dot4, pairing, vec, squareVec, Overlap.moved, abs_mul] using
    (le_abs_self _).trans (dot4_bound hu w v)

/-- The joint prefix test costs one relative error, independently of the
number of tensor coordinates. The four tuples may have common labels. -/
theorem low_test (hk : k+2 ≤ n) (he : 0 ≤ ε) (hm : μ.Mixes (Tuples n k) ε)
    (hv : ν.Mixes (Tuples n k) 0) (P : Tuples n p) (D : Fin p → Finset (Fin n))
    (I : Finset (Fin p)) (room : I.card + 4*q ≤ k) (norm : energy u ≤ 1)
    (off : Avoids P u) (w : A n) :
    |∑ v, if I ⊆ meets P D v then diff μ ν v * dot4 u v w else 0| ≤ ε := by
  have expansion : (∑ v, if I ⊆ meets P D v then diff μ ν v * dot4 u v w else 0) =
      ∑ x : Vec n q, (∑ v, if I ⊆ meets P D v then diff μ ν v * vec u v x else 0)
        * vec u w x := by
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    by_cases h : I ⊆ meets P D v
    · simp only [h, ↓reduceIte, dot4, pairing, mul_sum, mul_assoc]
    · simp [h]
  rw [expansion]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ε * ν.mean (fun v => ∑ x, |vec u w x| * |vec u v x|) := by
      rw [ν.linear_sum univ (fun x v => |vec u w x| * |vec u v x|), mul_sum]
      apply sum_le_sum
      intro x _
      obtain ⟨b, hb, z, f, ho, eq⟩ := compress_vec P off x
      have bound := Plain.low_entry hk he hm hv P D I (by omega : I.card + b ≤ k) z f ho
      simp_rw [eq] at bound
      rw [abs_mul, ν.scale, mul_comm |vec u w x|, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right bound (abs_nonneg _)
    _ ≤ ε := mul_le_of_le_one_right he (ν.cap _ _ fun v _ => abs_dot4 norm w v)

#print axioms Babai.Alt.Reading.Plain.low_test

end Babai.Alt.Reading.Plain
end
