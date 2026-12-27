import OpenCore

/-!
# One coupling for all repeated grids

Condition on the K grids.  The letters in their lists, counted before
deduplication, number K * card P * l.  Resampling on their union fixes
every input picked in every grid, even when some of the lists repeat
letters.  No conditioning on successful detection is needed.  The exact
diagonal formula also allows an estimate by the occupied restrictions
when the ambient counting bound is too large.
-/

noncomputable section
open Finset Babai.Alt Vtlean.NonVN
namespace Diameter250.Faster.Independent.GridCouple
open Core
variable {n l K : ℕ} {P : Type} [Fintype P]

/-- Distinct letters across all lists in all grids. -/
def letters (z : Fin K → Grid P n l) : Finset (Fin n) :=
  univ.image (fun a : (Fin K × P) × Fin l => z a.1.1 a.1.2 a.2)

lemma letters_card (z : Fin K → Grid P n l) :
    (letters z).card ≤ K * Fintype.card P * l := by
  unfold letters
  apply card_image_le.trans
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma pick_mem (z : Fin K → Grid P n l) (k : Fin K) (i : Index P l) (c : P) :
    pick (z k) i c ∈ letters z :=
  mem_image.mpr ⟨((k,c),i c),mem_univ _,rfl⟩

def paired (S : Finset (A n)) (R : ℝ) (z : Fin K → Grid P n l) : Law (A n × A n) :=
  Resample.joint (words S R) (Resample.restrict (fun b : A n => b.val) (letters z))

open Classical in
lemma diagonal_exact (S : Finset (A n)) (R : ℝ) (z : Fin K → Grid P n l) :
    (paired S R z).pr (fun p => p.1 = p.2) =
      ((ball S R).image (Resample.restrict (fun b : A n => b.val) (letters z))).card /
        ((ball S R).card : ℝ) :=
  Resample.diagonal_exact (B := ball S R) ⟨1,one_ball _ _⟩
    (Resample.restrict (fun b : A n => b.val) (letters z))

theorem couple [NeZero n] (S : Finset (A n)) (R : ℝ) :
    ∃ J : (Fin K → Grid P n l) → Law (A n × A n), ∀ z,
      (J z).IsCoupling (words S R) (words S R) ∧
      (∀ p ∈ (J z).support, p.1 ∈ ball S R ∧ p.2 ∈ ball S R ∧
        ∀ k i, move p.1 (pick (z k) i) = move p.2 (pick (z k) i)) ∧
      (J z).pr (fun p => p.1 = p.2) ≤
        (n:ℝ) ^ (K * Fintype.card P * l) / (ball S R).card := by
  refine ⟨paired S R, fun z => ?_⟩
  have h := Resample.on_letters (B := ball S R) ⟨1,one_ball _ _⟩
    (fun b : A n => b.val) (letters z)
  refine ⟨h.1, ?_, h.2.2.2.trans ?_⟩
  · intro p hp
    obtain ⟨hx,hy,agree⟩ := h.2.1 p hp
    refine ⟨hx,hy,fun k i => funext fun c => ?_⟩
    exact agree _ (pick_mem z k i c)
  · have one : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (NeZero.pos n)
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ one (letters_card z)) (Nat.cast_nonneg _)

end Diameter250.Faster.Independent.GridCouple
end
