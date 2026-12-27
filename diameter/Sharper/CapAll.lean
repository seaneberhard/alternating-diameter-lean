import CapClip
import CapLip

/-! Successive line caps. No commutativity between different caps is needed.
Each new cap decreases the array pointwise, so its cost is bounded by the
corresponding excess in the original array. -/
noncomputable section
open Finset Babai.Alt
namespace Diameter250.Faster.Independent.CapAll
open Core CapBase

variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} [NeZero n]
  {D E : ℝ} {J : Input P n → ℝ}

theorem cap_on (hD : 0 < D) (hJ : ∀ z, 0 ≤ J z)
    (hE : ∀ d, (unif (Input P n)).ex (fun z => max 0 (line J d z - D)) ≤ E)
    (s : Finset P) :
    ∃ K : Input P n → ℝ, (∀ z, 0 ≤ K z) ∧ (∀ z, K z ≤ J z) ∧
      (∀ d ∈ s, ∀ z, line K d z ≤ D) ∧
      (unif (Input P n)).ex J - (s.card : ℝ) * E ≤ (unif (Input P n)).ex K ∧
      ∀ g : A n, (unif (Input P n)).ex (fun z => |K z - K (move g z)|) ≤
        2 ^ s.card * (unif (Input P n)).ex (fun z => |J z - J (move g z)|) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨J, hJ, fun _ => le_rfl, by simp, by simp, by simp⟩
  | @insert d s hd ih =>
    obtain ⟨K,hK,hKJ,hL,hM,hV⟩ := ih
    obtain ⟨hp,hk,hl,hm⟩ := CapClip.clip_bounds hD hK d
    refine ⟨clip D K d, hp, fun z => (hk z).trans (hKJ z), ?_, ?_, ?_⟩
    · intro e he z
      rcases mem_insert.mp he with rfl | he
      · exact hl z
      · exact (Law.ex_mono (unif (Fin n)) fun x => hk (Function.update z e x)).trans (hL e he z)
    · have hcost : (unif (Input P n)).ex (fun z => max 0 (line K d z - D)) ≤ E := by
        refine le_trans ?_ (hE d)
        apply Law.ex_mono
        intro z
        exact max_le_max le_rfl (sub_le_sub
          (Law.ex_mono (unif (Fin n)) fun x => hKJ (Function.update z d x)) le_rfl)
      rw [card_insert_of_notMem hd, Nat.cast_add, Nat.cast_one]
      linarith only [hm, hM, hcost]
    · intro g
      rw [card_insert_of_notMem hd, pow_succ', mul_assoc]
      exact (CapLip.clip_variation hD hK d g).trans
        (mul_le_mul_of_nonneg_left (hV g) (by norm_num))

theorem cap_all (hD : 0 < D) (hJ : ∀ z, 0 ≤ J z)
    (hE : ∀ d, (unif (Input P n)).ex (fun z => max 0 (line J d z - D)) ≤ E) :
    ∃ K : Input P n → ℝ, (∀ z, 0 ≤ K z) ∧ (∀ z, K z ≤ J z) ∧
      (∀ d z, line K d z ≤ D) ∧
      (unif (Input P n)).ex J - (Fintype.card P : ℝ) * E ≤ (unif (Input P n)).ex K ∧
      ∀ g : A n, (unif (Input P n)).ex (fun z => |K z - K (move g z)|) ≤
        2 ^ Fintype.card P * (unif (Input P n)).ex (fun z => |J z - J (move g z)|) := by
  obtain ⟨K,hK,hKJ,hL,hM,hV⟩ := cap_on hD hJ hE Finset.univ
  rw [card_univ] at hM hV
  exact ⟨K, hK, hKJ, fun d => hL d (mem_univ d), hM, hV⟩

end Diameter250.Faster.Independent.CapAll
end
