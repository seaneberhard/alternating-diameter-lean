import Lifting.LawCorrespondence
import Ten.TransportCosts
import Route.Step03

/-!
# Using the short set as its own alphabet
-/
open Real Equiv Filter Finset Babai Babai.Alt Babai.Alt.Slot Vtlean.NonVN
open Diameter250 Diameter250.Initial Diameter250.Later
open Ten.Passage.Chain
open scoped Classical
noncomputable section
namespace StartLaw

variable {n k m t d j b : ℕ} {R r : ℝ} {D : Ten.Law.Gauge (A n)}
    {S B : Finset (A n)} {g : A n} {I P : Finset (Fin n)} {G H : Arcs n}

/-- B is the alphabet for the tuple law. S is used only for shifts. -/
structure Separate (S B : Finset (A n)) : Prop where
  large : log (n:ℝ)^(257/100:ℝ) ≤ volume S 1
  mobile : ∀ v ∈ ball S 2, v ≠ 1 → n < 4*(moved v).card
  cover : ball S (2+4*(n:ℝ)) ⊆ ball B 1

theorem separateLetters (r : (n:ℝ)^(1.00000005:ℝ) ≤ R)
    (fit : (2+4*(n:ℝ))*seedRadius n ≤ (n:ℝ)^(1.00000005:ℝ))
    (short : 2*seedRadius n ≤ (n:ℝ)^(3.1:ℝ))
    (q : Quarter D) (h : RichSeed D) (l : 1 ≤ log (n:ℝ)) :
    Separate (lettersAt D (seedRadius n)) (lettersAt D R) := by
  let S := lettersAt D (seedRadius n)
  have size : log (n:ℝ)^(257/100:ℝ) ≤ log (S.card:ℝ) := by
    rw [show (257:ℝ)/100=2.57 by norm_num]
    exact cheapSeed h l
  have enough : 0 < (S.card:ℝ) := by
    by_contra! bad
    rw [le_antisymm bad (Nat.cast_nonneg _),log_zero] at size
    exact (rpow_pos_of_pos (zero_lt_one.trans_le l) _).not_ge size
  have u : ∀ g ∈ S, D.dist g ≤ seedRadius n := fun g hg => (letterMember g).mp hg
  have z : 0 ≤ seedRadius n := by unfold seedRadius;positivity
  refine ⟨size.trans (log_le_log enough (Nat.cast_le.mpr (card_le_card (subset_ball le_rfl)))),?_,?_⟩
  · intro g hg ne
    exact_mod_cast q g ne ((readWord z (by norm_num) u hg).trans short)
  intro g hg
  exact subset_ball le_rfl ((letterMember g).mpr
    ((readWord z (by positivity) u hg).trans (fit.trans r)))

theorem Separate.fixer (h : Separate S B) (hn : Tall n) (T : Finset (Fin n))
    (cheap : (T.card:ℝ)*log (n:ℝ) < log (n:ℝ)^(257/100:ℝ)) :
    ∃ g ∈ ball S 2, Pins g T ∧ n < 4*(moved g).card := by
  obtain ⟨g,hg,ne,p⟩ := nontrivial_fixer (by have := hn.size;omega)
    zero_le_one (rfl : T.card = T.card) (cheap.trans_le h.large)
  rw [mul_one] at hg
  exact ⟨g,hg,p,h.mobile g hg ne⟩

theorem Separate.escape (h : Separate S B) (hn : Tall n) : UnitTri.Escape S := by
  intro T cap
  have u := mul_lt_mul_of_pos_right cap hn.plus
  rw [← rpow_add_one hn.plus.ne'] at u
  have a := u.trans_le (rpow_le_rpow_of_exponent_le (by linarith only [hn.L] : 1 ≤ log (n:ℝ))
    (by norm_num : (151:ℝ)/100+1 ≤ 257/100))
  simpa only [UnitTri.anchor,mul_one] using h.fixer hn T a

theorem Separate.includeShort (h : Separate S B) : ball S 2 ⊆ ball B 1 :=
  (ball_mono (le_add_of_nonneg_right (by positivity))).trans h.cover

theorem Separate.shifts (h : Separate S B) (a : Full B 1 2 P G H d) :
    Shifts S (UnitTri.cost S) (ball B 1) P G H := by
  intro v hv g hg pin x y he
  let w := v*g*v⁻¹
  have g1 : g ∈ ball B 1 := by
    apply h.cover
    apply ball_mono _ hg
    unfold UnitTri.cost UnitTri.anchor
    exact le_of_eq (by ring)
  have hw : w ∈ ball B (3*1) :=
    ball_mono (by norm_num : (1:ℝ)+2*1 ≤ 3*1) (conjugate_length zero_le_one zero_le_one g1 hv)
  have fix : Pins w P := by
    intro i hi
    change v.val (g.val (v.val.symm i)) = i
    rw [pin _ (mem_image_of_mem _ hi),apply_symm_apply]
  have e := a.acts _ hw fix he
  have move (i : Fin n) : w.val (v.val i) = v.val (g.val i) := by
    change v.val (g.val (v.val.symm (v.val i))) = _
    rw [symm_apply_apply]
  rw [move,move] at e
  exact e

theorem four (hn : Tall n) (h : Separate S B) (mix : Level B 1 3) (top : 4 ≤ stop n) :
    Grows B (1+(3*1+3*1)) 4 (Tri.margin n^5*1) := by
  by_contra fail
  have f := hn.plus
  obtain ⟨P,G,H,d,q,t⟩ := scaled_obstruction (k:=2) (r:=1) hn (Tri.margin_size hn).1
    (by unfold fine;positivity : 0 < fine n) (finer hn) (Tri.margin_size hn).2
    (by push_cast;linarith only [spare_delta hn]) top zero_le_one zero_le_one
    (Grows.base (by decide) mix) le_rfl fail
  have small : P.card ≤ root n := by have := root_big hn;have := q.pins;omega
  have graph : Diagram P G H d :=
    ⟨hn,q.pos,by have := q.half;omega,small,q.sub,q.bounded,q.edges⟩
  obtain ⟨μ,samp⟩ := Tri.sample3 hn mix
  obtain ⟨o,m⟩ := Tri.source_row hn t
  let c : UnitTri.Data S := ⟨P,G,H,d,_,μ,graph,q.pins,t,h.shifts q,samp,o,m⟩
  exact c.impossible (h.escape hn)

end StartLaw
end

#print axioms StartLaw.separateLetters
#print axioms StartLaw.Separate.fixer
#print axioms StartLaw.Separate.escape
#print axioms StartLaw.Separate.shifts
#print axioms StartLaw.four
