import Incidences.Bound
import Incidences.Room

/-!
# Two commuting families in the first normal closure

This does not require the square of the fixed-point threshold to be
less than the degree. The ratio of typical to maximal orbit sizes
controls the losses instead.
-/
open Finset Real Filter Equiv Ten.LocalBreak ShortNormal WeightedTree Ten.Law Ten.Passage.Reduce
open Copies
open scoped Classical
noncomputable section
namespace Incidences
variable {n m q r : ℕ} {H K J M : Subgroup (A n)} {X Z : Finset (Fin n)}
    {U V W T : Finset (A n)} {a b u v p g : A n} {d : Gauge (A n)} {B R L D : ℝ}
    {x y z : Fin n} {f : Fin r → A n}
local notation "O" => Ten.LocalBreak.orbit

open Ten.Passage.Chain.Residual

theorem impossible {A C P : ℝ} (a : 0 < A) (l : A ≤ 4*D^2*C)
    (u : C*P ≤ 3*A) (w : 12*D^2<P) : False := by
  have z : 0 < P := lt_of_le_of_lt (by positivity) w
  linarith only [mul_le_mul_of_nonneg_right l z.le,
    mul_le_mul_of_nonneg_left u (sq_nonneg D),mul_lt_mul_of_pos_right w a]

theorem exclude (s : Limits n) (sp : Sparse d) (t : ClassWalk.Tests d H f)
    (cross : Across H K) (typical : ((little K).card:ℝ) ≤ (n:ℝ)^(0.998:ℝ))
    (small : ∀ x, ((O H x).card:ℝ)<(n:ℝ)^(0.533:ℝ))
    (room : R ≤ (n:ℝ)^(0.49:ℝ) ∨ InnerClass.Full d H) :
    Families.Exclusion H d R := by
  intro U V u v lu lv law
  have np := zero_lt_one.trans_le s.one
  have low : ∀ a ∈ V, d.dist a ≤ (n:ℝ)^(0.85:ℝ) := by
    intro x hx
    rcases room with h|h
    · exact ((v.2 _ hx).trans h).trans (rpow_le_rpow_of_exponent_le s.one (by norm_num))
    exact h _ (v.1 _ hx)
  have fewV : few V ((n:ℝ)^(0.533:ℝ)) := by
    intro a ha b hb ne
    apply sp _ _ (fun eq => ne (inv_mul_eq_one.mp eq))
    have e := d.triangle a⁻¹ b
    rw [d.rev] at e
    linarith only [e,low _ ha,low _ hb,s.cost,
      rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (0.96:ℝ),
      rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (0.85:ℝ)]
  have bounds : Sources H K U V ((n:ℝ)^(0.4645:ℝ)) ((n:ℝ)^(0.0685:ℝ)) :=
    ⟨by positivity,by positivity,cross,u.1,v.1,lv,by rw [←ratio s];exact fewV,law,by
      rw [←ratio s]; exact fun x => (small x).le⟩
  have mem : acts V (spanV V) := fun _ h => Subgroup.subset_closure h
  have limit : ((little (spanV V)).card:ℝ) ≤ (n:ℝ)^(0.998:ℝ) :=
    (countSmall (by positivity : 0 < (n:ℝ)^(0.4645:ℝ)) mem fewV (by positivity) lv).trans s.small
  obtain ⟨Z,g,h⟩ := big s typical limit
  have l := bounds.lower g t.sub np h
  have b := upper s t sp u.1 lu
    (room.imp_left (fun e _ m => (u.2 _ m).trans e))
  have pr := t.nonempty
  have pu : 0 < U.card := Nat.zero_lt_of_lt lu
  exact impossible (by positivity) l b s.win

def Excludes (d : Gauge (A n)) (H : Subgroup (A n)) :=
  ∀ R : ℝ, (R ≤ (n:ℝ)^(0.49:ℝ) ∨ InnerClass.Full d H) → Families.Exclusion H d R

theorem main {Y : Set (A n)} (s : Limits n) (c : ClassWalk.Allowance n)
    (sp : Sparse d) (pair : Pair Y a b) (mark : InnerClass.Marked d (span Y a))
    (rich : InnerClass.Rich d (span Y a)) : Excludes d (span Y a) := by
  obtain ⟨r,f,t⟩ := ClassWalk.tests c mark rich
  exact fun _ => exclude s sp t pair.commute pair.second.typical pair.first.small

#print axioms main
end Incidences
end
