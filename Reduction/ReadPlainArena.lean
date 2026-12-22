import Reduction.ReadPlain
import Reduction.Resampling

/-! The reserve ball and the current tuple law for a marking in the
full symmetric group. None of the generators needs to be even. -/
noncomputable section
open Real Finset Vtlean.NonVN
namespace Babai.Alt.Reading.Plain

variable {n k t : ℕ} {S : Finset (Perms n)}
  {R r : ℝ} {ν : Law (ball S r)}

/-- In the logarithmic bootstrap only the fixed reserve radius R pays
for the collision on the pins. The current law lives at radius r. -/
structure Arena (S : Finset (Perms n)) (R r : ℝ) (k : ℕ) (ν : Law (ball S r)) : Prop
    extends Large n where
  big : 1000000 ≤ Slot.height n
  low : 1000000 ≤ k
  top : k ≤ Boot.first n
  rich : 10^60*Real.log (n:ℝ)^2 ≤ volume S R
  base : 1 ≤ R
  radii : 2*(n:ℝ)*R ≤ r
  far : ∀ g ∈ ball S (2*R), g ≠ 1 → n < 4*(moved g).card
  mix : ν.Mixes (Tuples n k) (precision n k)

namespace Arena
variable (h : Arena S R r k ν)
include h

lemma room : k+2 ≤ n := h.toLarge.room (h.top.trans (Boot.first_stage h.toLarge).top)
lemma start : 2*R ≤ r := (mul_le_mul_of_nonneg_right
  (by linarith only [h.toLarge.one] : (2:ℝ) ≤ 2*n) (zero_le_one.trans h.base)).trans h.radii
lemma rad : 1 ≤ r := by linarith only [h.base,h.start]
lemma level : Level S r k := ⟨h.room,ν,h.mix⟩

end Arena

/-- Transport uses the ambient action on the tuples. -/
abbrev Reach (S : Finset (Perms n)) (r : ℝ) (t : ℕ) :=
  Reaches (ball S r) (Tuples n t)

lemma via_law (h : Level S r t) (ht : 1 ≤ t) : Reach S r t :=
  fun x y => h.transport ht x (y • x)

/-- For permutations, every target injective tuple is in that orbit. -/
lemma Reach.all (h : Reach S r t) (x y : Tuples n t) :
    ∃ g ∈ ball S r, g • x = y := by
  have : MulAction.IsPretransitive (Perms n) (Fin t ↪ Fin n) :=
    Equiv.Perm.isMultiplyPretransitive (Fin n) t
  obtain ⟨v,hv⟩ := MulAction.exists_smul_eq (Perms n) x y
  obtain ⟨g,hg,e⟩ := h x v
  exact ⟨g,hg,e.trans hv⟩

lemma align (h : Reach S r t) (_ht : t+2 ≤ n) {P Q : Slot.Listing n t}
    (p : Function.Injective P) (q : Function.Injective Q) :
    ∃ g ∈ ball S r, Slot.move g P = Q := by
  obtain ⟨g,hg,e⟩ := Reach.all h ⟨P,p⟩ ⟨Q,q⟩
  exact ⟨g,hg,funext fun i => DFunLike.congr_fun e i⟩

#print axioms Arena.level
#print axioms via_law
#print axioms Reach.all
#print axioms align
end Babai.Alt.Reading.Plain
end
