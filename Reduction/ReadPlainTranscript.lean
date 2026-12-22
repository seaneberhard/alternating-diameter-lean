import Reduction.ReadMixedSmooth

/-! Lemma 2.2. Each transcript fixes its own set of forward arrows,
including the arrows obtained from inverse queries. We compare one
transcript at a time and sum with the absolute values of the payoffs. -/

noncomputable section
open Finset
namespace Babai.Alt.Reading.Plain.Transcript

variable {n k m : ℕ} {B : Finset (Sym n)} {μ : Law B} {ε : ℝ}

/-- Left asks for an image, right for an inverse image. -/
abbrev Question (n : ℕ) := Fin n ⊕ Fin n

def answer (v : Sym n) : Question n → Fin n
  | .inl x => v x
  | .inr y => v.symm y

def source : Question n → Fin n → Fin n
  | .inl x, _ => x
  | .inr _, x => x

def target : Question n → Fin n → Fin n
  | .inl _, y => y
  | .inr y, _ => y

lemma answer_iff (v : Sym n) (q : Question n) (a : Fin n) :
    answer v q = a ↔ v (source q a) = target q a := by
  cases q with
  | inl x => exact Iff.rfl
  | inr y => exact v.symm_apply_eq.trans eq_comm

/-- Mixed prescriptions may repeat letters or be inconsistent. -/
theorem prescriptions (law : μ.Mixes (Tuples n k) ε) (hk : k ≤ n) (hm : m ≤ k)
    (q : Fin m → Question n) (a : Fin m → Fin n) :
    let E := fun v : Sym n => ∀ i, answer v (q i) = a i
    |μ.prob E - (randomPerm n).prob E| ≤ ε * (randomPerm n).prob E := by
  let D := univ.image (fun i => source (q i) (a i))
  have count : D.card ≤ k := card_image_le.trans (by rw [card_univ,Fintype.card_fin]; exact hm)
  refine MixedSmooth.query_diff (φ:=fun v => bit (∀ i, answer v (q i) = a i))
    law hk count ?_ (fun _ => bit_pos _)
  intro v w same
  apply congrArg bit
  apply propext
  refine forall_congr' fun i => ?_
  rw [answer_iff,answer_iff,same _ (mem_image_of_mem _ (mem_univ i))]

/-- A transcript is certified by the queried sources on its own path. -/
def Certified {I : Type*} (T : Sym n → I) (m : ℕ) : Prop :=
  ∀ v, ∃ U : Finset (Fin n), U.card ≤ m ∧
    ∀ w, T w = T v ↔ ∀ x ∈ U, w x = v x

/-- No finiteness requirement on the codomain. Only realised transcripts
occur in the sum. -/
theorem signed {I : Type*} (law : μ.Mixes (Tuples n k) ε) (hk : k ≤ n)
    {T : Sym n → I} (ht : Certified T m) (hm : m ≤ k) (f : I → ℝ) :
    |μ.mean (fun v => f (T v)) - (randomPerm n).mean (fun v => f (T v))| ≤
      ε * (randomPerm n).mean (fun v => |f (T v)|) := by
  classical
  let D := univ.image T
  have allT (v : Sym n) : T v ∈ D := mem_image_of_mem T (mem_univ v)
  rw [← μ.push_sum T (fun v _ => allT v) f,
    ← (randomPerm n).push_sum T (fun v _ => allT v) f,
    ← (randomPerm n).push_sum T (fun v _ => allT v) (fun i => |f i|),
    ← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  obtain ⟨v,_,rfl⟩ := mem_image.mp hi
  obtain ⟨U,hu,cell⟩ := ht v
  have compare : |μ.mass T (T v) - (randomPerm n).mass T (T v)| ≤
      ε * (randomPerm n).mass T (T v) := by
    refine MixedSmooth.query_diff (φ:=fun w => bit (T w = T v))
      law hk (hu.trans hm) ?_ (fun _ => bit_pos _)
    intro w u same
    refine congrArg bit (propext ?_)
    rw [cell w,cell u]
    exact forall_congr' fun x => forall_congr' fun hx => by rw [same x hx]
  rw [← sub_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right compare (abs_nonneg _)

/-- The newest answer is first. The next question is an arbitrary
function of the entire list so far. -/
def answers (ask : List (Fin n) → Question n) : ℕ → Sym n → List (Fin n)
  | 0, _ => []
  | t+1, v => answer v (ask (answers ask t v)) :: answers ask t v

theorem certified_answers (ask : List (Fin n) → Question n) (m : ℕ) :
    Certified (answers ask m) m := by
  induction m with
  | zero =>
    intro v
    exact ⟨∅,le_rfl,fun w => by simp [answers]⟩
  | succ m ih =>
    intro v
    obtain ⟨U,hu,cell⟩ := ih v
    let q := ask (answers ask m v)
    let a := answer v q
    let x := source q a
    have e : v x = target q a := (answer_iff v q a).mp rfl
    refine ⟨insert x U,(card_insert_le _ _).trans (Nat.succ_le_succ hu),?_⟩
    intro w
    have eq : answer w q = a ↔ w x = v x := by rw [e]; exact answer_iff w q a
    simp only [answers,List.cons.injEq]
    constructor
    · rintro ⟨first,tail⟩
      rw [tail] at first
      intro y hy
      rcases mem_insert.mp hy with rfl|h
      · exact eq.mp first
      exact (cell w).mp tail y h
    · intro h
      have tail := (cell w).mpr (fun y hy => h y (mem_insert_of_mem hy))
      refine ⟨?_,tail⟩
      rw [tail]
      exact eq.mpr (h x (mem_insert_self _ _))

/-- The signed comparison for arbitrary adaptive forward and inverse
questions. An early stop can be padded with ignored questions. -/
theorem adaptive_signed (law : μ.Mixes (Tuples n k) ε) (hk : k ≤ n) (hm : m ≤ k)
    (ask : List (Fin n) → Question n) (f : List (Fin n) → ℝ) :
    |μ.mean (fun v => f (answers ask m v)) -
      (randomPerm n).mean (fun v => f (answers ask m v))| ≤
      ε * (randomPerm n).mean (fun v => |f (answers ask m v)|) :=
  signed law hk (certified_answers ask m) hm f

theorem adaptive_nonneg (law : μ.Mixes (Tuples n k) ε) (hk : k ≤ n) (hm : m ≤ k)
    (ask : List (Fin n) → Question n) (f : List (Fin n) → ℝ) (pos : ∀ t, 0 ≤ f t) :
    |μ.mean (fun v => f (answers ask m v)) -
      (randomPerm n).mean (fun v => f (answers ask m v))| ≤
      ε * (randomPerm n).mean (fun v => f (answers ask m v)) := by
  simpa only [abs_of_nonneg (pos _)] using adaptive_signed law hk hm ask f

#print axioms prescriptions
#print axioms adaptive_signed
#print axioms adaptive_nonneg

end Babai.Alt.Reading.Plain.Transcript
end
