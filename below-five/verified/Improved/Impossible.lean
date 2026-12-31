import Improved.Pins
import Improved.FirstTransport

/-!
# A preserved balanced set rules out the obstruction
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial
open Later
variable {n k m t d : ℕ} {S : Finset (A n)} {r R : ℝ}
variable {G H : Arcs n} {x y : Fin n} {P W T : Finset (Fin n)}
variable {B : Finset (A n)} {μ : Babai.Law B}

variable {v g : A n}

def Shifts (S : Finset (A n)) (r : ℝ) (B : Finset (A n)) (P : Finset (Fin n))
    (G H : Arcs n) : Prop :=
  ∀ {v}, v ∈ B → ∀ {g}, g ∈ ball S r → Pins g (P.image v.val.symm) →
    ∀ {x y}, (v.val x,v.val y) ∈ G → (v.val (g.val x),v.val (g.val y)) ∈ H

def anchor {n : ℕ} (S : Finset (A n)) : ℝ :=
  if log (n:ℝ)^(257/100:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ)) then (n:ℝ)^(1/1000:ℝ) else (n:ℝ)

lemma anchor_nonneg (S : Finset (A n)) : 0 ≤ anchor S := by
  unfold anchor
  split <;> positivity

lemma anchor_le (hn : Tall n) (S : Finset (A n)) : anchor S ≤ (n:ℝ) := by
  unfold anchor
  split
  · exact (rpow_le_rpow_of_exponent_le hn.one.le
      (by norm_num : (1:ℝ)/1000 ≤ 1)).trans_eq (rpow_one _)
  · exact le_rfl

lemma anchor_eq (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S ((n:ℝ)^(1/1000:ℝ))) :
    anchor S = (n:ℝ)^(1/1000:ℝ) := by
  unfold anchor
  split
  · rfl
  · contradiction

lemma anchor_volume (v : log (n:ℝ)^(257/100:ℝ) ≤ volume S (n:ℝ)) :
    log (n:ℝ)^(257/100:ℝ) ≤ volume S (anchor S) := by
  unfold anchor
  split
  · assumption
  · exact v

def Escape (S : Finset (A n)) : Prop :=
  ∀ T : Finset (Fin n), (T.card:ℝ) < log (n:ℝ)^(151/100:ℝ) →
    ∃ g ∈ ball S (2*anchor S), Pins g T ∧ n < 4*(moved g).card

/-- In the restricted action a large-support witness is a single generator. -/
def ShortEscape (S : Finset (A n)) : Prop :=
  ∀ T : Finset (Fin n), (T.card:ℝ) < log (n:ℝ)^(151/100:ℝ) →
    ∃ g ∈ ball S 2, Pins g T ∧ n < 4*(moved g).card

lemma Shifts.invariant (a : Shifts S r B P G H)
    (hv : v ∈ B) (hg : g ∈ ball S r) (pin : Pins g (P.image v.val.symm))
    (stable : ∀ i ∈ W, g.val i ∈ W) (eq : g.val x = y) :
    count G W x v.val ≤ count H W y v.val := by
  have b := Pair.permutes stable
  unfold count tally
  nth_rw 2 [←b]
  rw [sum_image g.val.injective.injOn]
  apply sum_le_sum
  intro i _
  apply bit_mono
  intro e
  rw [←eq]
  exact row_iff.mpr (a hv hg pin (row_iff.mp e))

theorem Diagram.impossible (a : Diagram P G H d) (rad : (n:ℝ)*2 ≤ r)
    (move : Shifts S r B P G H) (esc : ShortEscape S) (h : Sample μ)
    (pr : Preserved S 1 T W) (price : affordable T) (b : Balanced W d) : False := by
  obtain ⟨f,hf,sep⟩ := a.family h b
  obtain ⟨g,hg,p,far⟩ := esc _ (budget a.tall price f a.pins)
  obtain ⟨x,hx,hy,diff⟩ := outside (W:=W) far (by have := b.small;omega)
  obtain ⟨i,w⟩ := sep _ hx _ hy diff
  have z : Pins g (P.image (f i).val.symm) := by
    intro j hj
    exact p _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hj⟩))
  have u : Pins g T := fun j hj => p j (mem_union_left _ hj)
  have c : (2:ℝ) ≤ r :=
    (le_mul_of_one_le_left (by positivity) a.tall.one.le).trans rad
  simp only [Preserved,mul_one] at pr
  rcases w with l|l
  · exact (not_lt.mpr (move.invariant (hf i) (ball_mono c hg) z (pr _ hg u) rfl)) l
  exact (not_lt.mpr (move.invariant (hf i) (ball_mono c (mem_ball_inv hg))
    (Pair.pin_inverse z) (pr _ (mem_ball_inv hg) (Pair.pin_inverse u))
    (g.val.symm_apply_apply x))) l

end Diameter250.Initial
