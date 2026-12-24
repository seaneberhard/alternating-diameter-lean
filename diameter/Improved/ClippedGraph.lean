import Improved.FindSets

/-!
# The graph obtained by clipping triples
-/
noncomputable section
open Real Finset Vtlean.NonVN Babai Babai.Alt Babai.Alt.Slot
namespace Diameter250.Initial.Duo
open Later Classical
variable {n m i j d k : ℕ} {S B : Finset (A n)} {μ : Babai.Law B}
  {G H : Arcs n} {x y z : Fin n} {P Q T U V W Y Z : Finset (Fin n)}
  {a b c e r s t p q : ℝ} {σ τ g : A n}


lemma rows_of_bound (h : Bounded H d) : Caps (row H) d := by
  refine ⟨fun x => Nat.cast_le.mpr (h.out x),?_⟩
  intro x
  have c : col (row H) x = Initial.col H x := by ext y;simp
  rw [c]
  exact Nat.cast_le.mpr (h.into x)

lemma from_full (q : Full S (10*r) 1 P G H d) (hr : 0 ≤ r) :
    Guarded S (20*r) P (row G) (row H) := by
  refine ⟨fun _ _ hx => row_iff.mpr (q.sub (row_iff.mp hx)),?_⟩
  intro g hg x y xy
  exact row_iff.mpr (q.acts g (ball_mono (by linarith only [hr] : 20*r ≤ 3*(10*r))
    hg.1) hg.2 (row_iff.mp xy))

lemma dense_initial {ν : Babai.Law (ball S r)} (h : Draw ν) (hr : 0 ≤ r)
    (q : Full S (10*r) 1 P G H d) (t : (1-2* fine n)*n*d ≤ (G.card:ℝ))
    (gt : (n:ℝ) ≤ 2*d) :
    Controls S (8*r) (allowance n) := by
  have c := rows_of_bound q.bounded
  have hi : 100*(d:ℝ) ≤ 51*n := by exact_mod_cast (show 100*d ≤ 51*n by
    have := q.half;omega)
  obtain ⟨x,b⟩ := large_row (F:=row G) (b:=(1-2* fine n)*d) h.tall
    (by rw [show total (row G) = G.card from row_sum G];linarith only [t])
  have p := (card_insert_le x P).trans (show P.card + 1 ≤ 3 by rw [q.pins];decide)
  have k : (1:ℝ) ≤ root n := by exact_mod_cast (show 1 ≤ root n by
    have := root_big h.tall;omega)
  have v : 2*fine n ≤ 1/100 := by
    have w := (log_fine h.tall).trans (root_inverse h.tall)
    have e : 1/(4*(root n:ℝ)) ≤ 1/100 :=
      one_div_le_one_div_of_le (by norm_num) (by
        have f : (15000:ℝ) ≤ root n := by exact_mod_cast root_big h.tall
        linarith only [f])
    simpa only [fine,div_eq_mul_inv] using w.trans e
  apply direct (s:=19/10) h hr le_rfl (by linarith only [k]) p (((from_full q hr).row x).down (by linarith only [hr]))
  · linarith only [b,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg d),gt,h.tall.pos]
  linarith only [c.out x,hi,h.tall.pos]

lemma clipped {ν : Babai.Law (ball S r)} (h : Draw ν) (hr : 0 ≤ r)
    (q : Full S (10*r) 1 P G H d) (t : (1-2* fine n)*n*d ≤ (G.card:ℝ)) :
    Controls S (8*r) (allowance n) := by
  by_cases e : (n:ℝ) ≤ 2*d
  · exact dense_initial h hr q t e
  have c := rows_of_bound q.bounded
  have g := from_full q hr
  have z : Loopless (row G) := fun _ h => q.bounded.simple _ (q.sub (row_iff.mp h))
  have f : (1-2/log (n:ℝ)^2)*n*d ≤ total (row G) := by
    rw [show total (row G) = G.card from row_sum G]
    simpa only [fine,div_eq_mul_inv] using t
  by_cases low : 2 ≤ d
  · let D : Base S r d :=
      ⟨ν,h,hr,by exact_mod_cast low,le_of_not_ge e,P,row G,row H,q.pins.le,g,c,f,fun _ => z⟩
    exact D.controls
  have o : d = 1 := by have := q.pos;omega
  subst d
  have a : (1-2/log (n:ℝ)^2)*n*((1:ℝ)+1) ≤ total (loops (row G)) := by
    rw [z.total_insert]
    push_cast at f
    have p := h.tall.plus
    linarith only [f,mul_nonneg (by positivity : 0 ≤ 2/log (n:ℝ)^2)
      (Nat.cast_nonneg (α:=ℝ) n)]
  let D : Base S r ((1:ℕ)+1:ℝ) :=
    ⟨ν,h,hr,by norm_num,by push_cast;linarith only [h.tall.huge],P,_,_,q.pins.le,g.with_loops,
      c.with_loops,by simpa only [Nat.cast_one] using a,by push_cast;norm_num⟩
  exact D.controls

end Diameter250.Initial.Duo
